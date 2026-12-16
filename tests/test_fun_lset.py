import unittest

from pyttr.categorical import BType, Fun, PType, Pred, Rec
from pyttr.utils import lset


class FunLabelledSetTests(unittest.TestCase):
    def setUp(self):
        self.ind = BType('Ind')
        self.run = Pred('run', [self.ind])
        self.r = Pred('r', [self.ind, self.ind])

    def test_paper_examples_and_alpha_equivalence(self):
        ind, run, r = self.ind, self.run, self.r
        def s(**fields):
            return frozenset(fields.items())
        expected = s(**{'lambda': ind, 'body': s(pred=run, arg1='body.arg1')})
        self.assertEqual(lset(Fun('v', ind, PType(run, ['v']))), expected)
        self.assertEqual(lset(Fun('x', ind, PType(run, ['x']))), expected)
        nested = Fun('v1', ind, Fun('v2', ind, PType(r, ['v1', 'v2'])))
        self.assertEqual(lset(nested), s(**{'lambda': ind, 'body': s(**{
            'lambda': ind, 'body': s(pred=r, arg1='body.body.arg1', arg2='body.arg2')})}))
        inner = Fun('v2', ind, PType(r, ['v2', 'v1']))
        outer = Fun('v1', ind, PType(r, ['v1', inner]))
        self.assertEqual(lset(outer), s(**{'lambda': ind, 'body': s(
            pred=r, arg1='body.arg1', arg2=s(**{'lambda': ind, 'body': s(
                pred=r, arg1='body.arg1', arg2='body.arg2.body.arg2')}))}))

    def test_nested_lists_in_record_fields(self):
        paths = ['y', ['x', 'x']]
        value = Rec({'e': ('relation', paths)})
        self.assertEqual(lset(value), frozenset({('e', ('relation', ('y', ('x', 'x'))))}))
        self.assertEqual(paths, ['y', ['x', 'x']])

    def test_shadowing_records_and_free_variables(self):
        ind = self.ind
        value = Fun('x', ind, Rec({'a': 'x', 'b': Fun('x', ind, Rec({'c': 'x', 'd': 'free'}))}))
        self.assertEqual(lset(value), frozenset({
            ('lambda', ind), ('body', frozenset({
                ('a', 'body.a'), ('b', frozenset({
                    ('lambda', ind), ('body', frozenset({('c', 'body.c'), ('d', 'free')}))}))}))}))
        self.assertEqual(lset(Fun('x', ind, 'x')),
                         frozenset({('lambda', ind), ('body', 'body')}))


if __name__ == '__main__':
    unittest.main()
