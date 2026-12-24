"""Unit tests for the pending-skip rule of tools/check_doc_examples.py."""

import tempfile
import unittest
from pathlib import Path

from tools import check_doc_examples as cde


def page(reason):
    return f'Text.\n\n<!-- doc-example: skip reason="{reason}" -->\n```metel\nfun main() {{}}\n```\n'


class PendingSkipTests(unittest.TestCase):
    def problems(self, reason, issue=("open", "v0.18.0")):
        with tempfile.TemporaryDirectory() as tmp:
            doc = Path(tmp) / "x.md"
            doc.write_text(page(reason))
            return cde.pending_skip_problems([doc], fetch=lambda repo, num: issue)

    def test_a_pending_skip_must_name_an_issue(self):
        problems, _ = self.problems("pending: not built")
        self.assertEqual(1, len(problems))
        self.assertIn("names no issue", problems[0])

    def test_an_open_milestoned_issue_passes(self):
        self.assertEqual(([], []), self.problems("pending: metel-core#847 not built"))
        self.assertEqual(([], []), self.problems("pending: #847 not built"))

    def test_a_closed_or_unscheduled_issue_fails(self):
        self.assertIn("is closed", self.problems("pending: #1 x", ("closed", "v0.1.0"))[0][0])
        self.assertIn("no milestone", self.problems("pending: #1 x", ("open", None))[0][0])

    def test_an_unreachable_api_is_reported_not_failed(self):
        self.assertEqual(([], ["metel-core#1"]), self.problems("pending: #1 x", None))

    def test_a_missing_issue_or_a_pull_request_fails(self):
        self.assertIn("does not exist", self.problems("pending: #9 x", cde.MISSING)[0][0])
        self.assertIn("pull request", self.problems("pending: #9 x", cde.NOT_AN_ISSUE)[0][0])

    def test_case_and_leading_space_do_not_hide_a_pending_skip(self):
        self.assertIn("names no issue", self.problems(" Pending: later")[0][0])

    def test_other_skips_are_not_concerned(self):
        self.assertEqual(([], []), self.problems("elided body"))


if __name__ == "__main__":
    unittest.main()
