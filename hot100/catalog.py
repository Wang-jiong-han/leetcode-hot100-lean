"""Refresh the checked-in problem index from the public study plan."""

import json
from pathlib import Path
from urllib.request import urlopen

URL = "https://leetcode.cn/studyplan/top-100-liked/"
INDEX = Path(__file__).with_name("index.tsv")


def extract(html):
    groups, _ = json.JSONDecoder().raw_decode(html.split('"planSubGroups":', 1)[1])
    rows = [
        (q["questionFrontendId"], g["name"], q["translatedTitle"], q["titleSlug"])
        for g in groups
        for q in g["questions"]
    ]
    if len(rows) != 100 or len({row[0] for row in rows}) != 100:
        raise ValueError("unexpected study plan")
    INDEX.write_text("".join("\t".join(row) + "\n" for row in rows), encoding="utf-8")


if __name__ == "__main__":
    with urlopen(URL, timeout=30) as response:
        extract(response.read().decode())
