from pathlib import Path
from unittest import TestCase

from blood_source import extract_blood
from from_source import check_source
from planner import safety

SOURCE = (Path(__file__).resolve().parents[1]/'extraction/channel.blood').read_text()


class Channel(TestCase):
    def test_retransmission(self):
        for fault in (False, True):
            src = SOURCE.replace('data && fresh', 'data') if fault else SOURCE
            r = check_source(src, 3, 16, safety(), language='blood', width=3, backend='bfs')
            self.assertEqual(r['verdict'], 'violation' if fault else 'safe_through')
            self.assertEqual(r['inputs'], [0,0] if fault else [])

    def test_reject(self):
        for new in ['send(event)', 's[event]', 's[7]', 'event + 1u64', 'true; return s', 'data || fresh && data']:
            with self.assertRaises(ValueError):
                extract_blood(SOURCE.replace('data && fresh', new),3,3,4)
        with self.assertRaises(ValueError):
            extract_blood(SOURCE,4,3,4)

    def test_fairness_refused(self):
        r = safety()
        r['nodes'].append(dict(op='step',name='action',left=0,right=0))
        r['queries'][0]['fair'].append(dict(id=2,strong=False))
        self.assertEqual(check_source(SOURCE,3,4,r,language='blood',width=3)['verdict'],'unknown')
