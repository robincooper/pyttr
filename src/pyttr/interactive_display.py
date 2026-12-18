"""Interactive HTML display of objects with LaTeX representations."""

from html import escape
from inspect import signature
from itertools import count
import json

from .core.records import Rec
from .core.record_types import RecTypeStructure
from .core.model import Possibility
from .utils import to_latex


_STYLE = """
<style>
  html, body { margin: 0; background: #fff; color: #222; }
  .pyttr-display { padding: 20px; font: 18px/1.5 Georgia, 'Times New Roman', serif; }
  .pyttr-record { display: inline-flex; align-items: stretch; vertical-align: middle; }
  .pyttr-bracket { width: 8px; flex: 0 0 8px; border-top: 2px solid currentColor; border-bottom: 2px solid currentColor; }
  .pyttr-bracket-left { border-left: 2px solid currentColor; }
  .pyttr-bracket-right { border-right: 2px solid currentColor; }
  .pyttr-fields { display: grid; grid-template-columns: max-content max-content max-content; column-gap: 10px; align-items: center; padding: 3px 10px; }
  .pyttr-label { text-align: left; white-space: nowrap; }
  .pyttr-op { text-align: center; }
  .pyttr-value { white-space: nowrap; }
  .pyttr-toggle { display: inline-block; margin-right: 4px; width: 16px; height: 16px; padding: 0; vertical-align: middle; border: 1px solid #aaa; border-radius: 3px; background: #fff; color: #222; font: 12px/14px Arial, sans-serif; cursor: pointer; }
  .pyttr-toggle:hover { background: #eee; }
  #pyttr-compound-math { position: relative; display: inline-block; }
  .pyttr-compound-toggle { position: absolute; z-index: 1; margin: 0; }
  .pyttr-ellipsis { color: #666; }
  .pyttr-record[data-collapsed="true"] > .pyttr-fields,
  .pyttr-record[data-collapsed="true"] > .pyttr-bracket { display: none; }
  .pyttr-record[data-collapsed="false"] > .pyttr-ellipsis { display: none; }
</style>
"""

_SCRIPT = """
<script>
document.addEventListener('click', function (event) {
  const button = event.target.closest('.pyttr-toggle');
  if (!button || button.classList.contains('pyttr-compound-toggle')) return;
  const record = button.nextElementSibling;
  const collapsed = record.dataset.collapsed !== 'true';
  record.dataset.collapsed = String(collapsed);
  button.textContent = collapsed ? '+' : '−';
  button.setAttribute('aria-expanded', String(!collapsed));
  button.setAttribute('aria-label', (collapsed ? 'Expand' : 'Collapse') + ' nested record');
});
</script>
"""

_RESIZE_SCRIPT = """
<script>
(() => {
  if (window.parent === window) return;
  const content = document.querySelector('.pyttr-display');
  const reportHeight = () => window.parent.postMessage({
    kind: 'pyttr-interactive-height',
    height: Math.ceil(content.getBoundingClientRect().height) + 2
  }, '*');
  new ResizeObserver(reportHeight).observe(content);
  window.addEventListener('load', reportHeight);
  window.addEventListener('message', event => {
    if (event.source === window.parent && event.data?.kind === 'pyttr-measure') {
      reportHeight();
    }
  });
})();
</script>
"""

_INLINE_ONLOAD = """((frame) => {
  window.addEventListener('message', event => {
    if (event.source !== frame.contentWindow ||
        event.data?.kind !== 'pyttr-interactive-height') return;
    const height = Number(event.data.height);
    if (Number.isFinite(height) && height > 0) {
      frame.style.height = Math.ceil(height) + 'px';
    }
  });
  frame.contentWindow.postMessage({kind: 'pyttr-measure'}, '*');
})(this)"""


def _latex(obj, *, anglebrackets=False):
    method = getattr(obj, 'to_latex', None)
    if callable(method):
        try:
            signature(method).bind([])
        except TypeError:
            latex = method()
        else:
            latex = to_latex(obj, anglebrackets=anglebrackets)
    else:
        latex = to_latex(obj, anglebrackets=anglebrackets)
    return latex


def _math(obj, *, anglebrackets=False, italic=False):
    latex = to_latex(obj, italic=True) if italic else _latex(
        obj, anglebrackets=anglebrackets
    )
    return '<span class="pyttr-math">\\(' + escape(latex) + '\\)</span>'


def _all_collapsibles(obj):
    """Find nested records and sets represented in an object's LaTeX."""
    collapsibles = []
    seen = set()

    def visit(value):
        if id(value) in seen or isinstance(value, (str, bytes, int, float, bool, type(None))):
            return
        seen.add(id(value))
        if isinstance(value, RecTypeStructure):
            if value is not obj:
                collapsibles.append(value)
            children = value.comps.values()
        elif isinstance(value, Rec):
            if value is not obj:
                collapsibles.append(value)
            children = value.fields.values()
        elif isinstance(value, Possibility):
            children = (
                witnesses for _, witnesses in value._latex_entries()
            )
        elif isinstance(value, dict):
            children = value.values()
        elif isinstance(value, (set, frozenset)):
            if value is not obj:
                collapsibles.append(value)
            children = value
        elif isinstance(value, (list, tuple)):
            children = value
        else:
            try:
                attrs = vars(value)
            except TypeError:
                return
            ignored = {
                'poss', 'model', 'witness_cache', 'supertype_cache',
                'witness_conditions', 'witness_types', 'witness_funs',
            }
            children = (child for name, child in attrs.items() if name not in ignored)
        for child in children:
            visit(child)

    visit(obj)
    return collapsibles


def _make_template(latex, candidates, definitions, kinds, numbers):
    for value in sorted(candidates, key=lambda item: len(_latex(item)), reverse=True):
        source = _latex(value)
        if not source:
            continue
        while source in latex:
            number = str(next(numbers))
            kinds[number] = 'set' if isinstance(value, (set, frozenset)) else 'record'
            definitions[number] = _make_template(
                source, _all_collapsibles(value), definitions, kinds, numbers
            )
            latex = latex.replace(source, '\x01' + number + '\x02', 1)
    return latex


_COMPOUND_SCRIPT = r"""
<script>
(() => {
  const data = __STATE__;
  const math = document.getElementById('pyttr-compound-math');
  const collapsed = new Set();
  const expand = template => template.replace(/\u0001(\d+)\u0002/g, (_, id) => {
    const isSet = data.kinds[id] === 'set';
    const body = collapsed.has(id)
      ? (isSet ? '\\left\\{\\cdots\\right\\}' : '\\left[\\cdots\\right]')
      : expand(data.records[id]);
    const marker = '\\phantom{\\rule{16px}{16px}}';
    return isSet
      ? '\\cssId{pyttr-set-' + id + '}{' + marker + '}' + body
      : '\\cssId{pyttr-record-' + id + '}{' + marker + '}' + body;
  });
  const source = () => '\\(' + expand(data.root) + '\\)';
  math.textContent = source();
  // Notebook outputs may be hidden when MathJax first finishes typesetting.
  const controls = new Map();
  const positionButtons = () => {
    const mathRect = math.getBoundingClientRect();
    if (!mathRect.width || !mathRect.height) return;
    for (const [button, bodyNode] of controls) {
      const bodyRect = bodyNode.getBoundingClientRect();
      button.style.left = bodyRect.left - mathRect.left - button.offsetWidth - 2 + 'px';
      button.style.top = bodyRect.top - mathRect.top +
        (bodyRect.height - button.offsetHeight) / 2 + 'px';
    }
  };
  new ResizeObserver(positionButtons).observe(math);
  const placeButtons = () => {
    controls.clear();
    for (const marker of math.querySelectorAll('[id^="pyttr-record-"], [id^="pyttr-set-"]')) {
      const id = marker.id.replace(/^pyttr-(?:record|set)-/, '');
      const isSet = data.kinds[id] === 'set';
      const bodyNode = marker.nextElementSibling;
      if (!bodyNode) continue;
      const button = document.createElement('button');
      button.type = 'button';
      button.className = 'pyttr-toggle pyttr-compound-toggle';
      button.dataset.id = id;
      button.textContent = collapsed.has(id) ? '+' : '−';
      button.setAttribute('aria-expanded', String(!collapsed.has(id)));
      button.setAttribute('aria-label', (collapsed.has(id) ? 'Expand' : 'Collapse') +
        (isSet ? ' nested set' : ' nested record'));
      math.appendChild(button);
      controls.set(button, bodyNode);
    }
    requestAnimationFrame(positionButtons);
  };
  window.addEventListener('load', () => MathJax.startup.promise.then(placeButtons));
  math.addEventListener('click', event => {
    const button = event.target.closest('.pyttr-compound-toggle');
    if (!button || !math.contains(button)) return;
    const id = button.dataset.id;
    if (collapsed.has(id)) collapsed.delete(id);
    else collapsed.add(id);
    MathJax.typesetClear([math]);
    math.textContent = source();
    MathJax.typesetPromise([math]).then(placeButtons);
  });
})();
</script>
"""


def _compound_html(obj):
    definitions = {}
    kinds = {}
    template = _make_template(
        _latex(obj), _all_collapsibles(obj), definitions, kinds, count()
    )
    if not definitions:
        return _math(obj)
    state = json.dumps({
        'root': template, 'records': definitions, 'kinds': kinds,
    }).replace('<', r'\u003c')
    return (
        '<span class="pyttr-math" id="pyttr-compound-math"></span>'
        + _COMPOUND_SCRIPT.replace('__STATE__', state)
    )


def _record_html(obj, ancestors):
    if id(obj) in ancestors:
        return '<span class="pyttr-ellipsis">[cycle]</span>'
    ancestors = ancestors | {id(obj)}
    is_type = isinstance(obj, RecTypeStructure)
    fields = obj.comps.items() if is_type else obj.fields.items()
    op = ':' if is_type else '='
    rows = []
    for label, value in fields:
        if isinstance(value, (Rec, RecTypeStructure)):
            shown = (
                '<button type="button" class="pyttr-toggle" aria-expanded="true" '
                'aria-label="Collapse nested record">−</button>'
                + _record_html(value, ancestors)
            )
        else:
            shown = _math(value, anglebrackets=is_type)
        rows.append(
            '<span class="pyttr-label">' + _math(label) + '</span>'
            '<span class="pyttr-op">' + op + '</span>'
            '<span class="pyttr-value">' + shown + '</span>'
        )
    return (
        '<span class="pyttr-record" data-collapsed="false">'
        '<span class="pyttr-bracket pyttr-bracket-left" aria-hidden="true"></span>'
        '<span class="pyttr-fields">' + ''.join(rows) + '</span>'
        '<span class="pyttr-bracket pyttr-bracket-right" aria-hidden="true"></span>'
        '<span class="pyttr-ellipsis">[ ⋯ ]</span>'
        '</span>'
    )


def render_interactive_html(obj):
    """Return HTML for a string, record, container, or object with ``to_latex``."""
    if isinstance(obj, (Rec, RecTypeStructure)):
        content = _record_html(obj, set())
    elif isinstance(obj, str):
        content = _math(obj, italic=True)
    elif isinstance(obj, (list, set, frozenset, tuple)) or callable(getattr(obj, 'to_latex', None)):
        content = _compound_html(obj)
    else:
        raise TypeError(
            'Interactive display requires a string, record, list, set, frozenset, tuple, '
            'or an object with to_latex()'
        )
    return (
        '<!doctype html><html><head><meta charset="utf-8">'
        + _STYLE + '</head><body><div class="pyttr-display">'
        + content + '</div>' + _SCRIPT + _RESIZE_SCRIPT
        + '<script>window.MathJax = {loader: {load: ["[tex]/html"]}, '
          'tex: {packages: {"[+]": ["html"]}}};</script>'
        + '<script src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-svg.js"></script>'
        + '</body></html>'
    )


def _resolve_backend(backend):
    if backend is None:
        return 'inline' if _in_notebook() else 'window'
    if backend not in ('inline', 'window'):
        raise ValueError("backend must be 'inline' or 'window'")
    return backend


def show_interactive(obj, backend=None):
    """Show LaTeX inline in a notebook or in a Qt window.

    The default backend is ``'inline'`` in notebooks and ``'window'`` elsewhere.
    Records, including those inside lists, sets, frozensets, tuples, and compound objects,
    can be collapsed by click.
    The window backend requires PySide6.
    MathJax is loaded from a CDN by both backends.
    """
    backend = _resolve_backend(backend)
    document = render_interactive_html(obj)
    if backend == 'inline':
        try:
            from IPython.display import display
        except ImportError as exc:
            raise RuntimeError('Inline display requires IPython') from exc
        # srcdoc keeps this view's script and styles independent of the notebook.
        # The sandboxed frame reports its height to this element after rendering
        # and whenever expanding a record changes the content size.
        frame = (
            '<iframe title="Interactive record" '
            'style="width:100%;height:80px;border:0" '
            'sandbox="allow-scripts" onload="'
            + escape(_INLINE_ONLOAD, quote=True) + '" srcdoc="'
            + escape(document, quote=True) + '"></iframe>'
        )
        return display({'text/html': frame}, raw=True)

    try:
        from PySide6.QtWidgets import QApplication
        from PySide6.QtWebEngineWidgets import QWebEngineView
        from PySide6.QtWebEngineCore import QWebEngineSettings
    except ImportError as exc:
        raise RuntimeError('Window display requires PySide6 (pip install pyttr2[display])') from exc

    if _in_notebook():
        from IPython import get_ipython
        get_ipython().run_line_magic('gui', 'qt6')
    app = QApplication.instance() or QApplication([])
    view = QWebEngineView()
    view.settings().setAttribute(
        QWebEngineSettings.WebAttribute.LocalContentCanAccessRemoteUrls, True
    )
    view.setWindowTitle('pyttr record')
    view.resize(760, 460)
    view.setHtml(document)
    view.show()
    _open_windows.append(view)
    if not _in_notebook():
        app.exec()
        _open_windows.remove(view)
    return view


def _in_notebook():
    try:
        from IPython import get_ipython
    except ImportError:
        return False
    shell = get_ipython()
    return shell is not None and shell.__class__.__name__ == 'ZMQInteractiveShell'


_open_windows = []
