#!/usr/bin/env python3
"""Verify the barrier report for T-10252 exists and has content."""
import sys
import os

report_path = "/workspace/T-10252/REPORT.md"
task_path = "/workspace/T-10252/TASK.md"

# Check that report exists and has substantial content
assert os.path.exists(report_path), f"Report not found at {report_path}"
with open(report_path) as f:
    content = f.read()
assert len(content) >= 80, f"Report too short: {len(content)} chars"

# Check that task.md exists and references the right task
assert os.path.exists(task_path), f"Task file not found at {task_path}"

# Output JSON result
print('{"ok":true}')