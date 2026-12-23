# Earlier evidence for 0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b

Six main-library certificates, their review records, Starter report and log,
source probes, audit outputs, original replay files and directory checksums.
The old author name Huang refers to Hong-Rui. This snapshot does not cover
any later revision. It predates the joint review.

The source archive retains 254 of the original 255 entries byte for byte.
The sole omission is the [GMT-stack chapter](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/content/gmt-foundations/brakke-flow.tex) in
`P6-accept/math-compat/brakke-flow.tex`. Obtain it from that exact revision
to verify the full historical SHA256SUMS. The original private ZIP digest was
`a34706fc16a41f2248c0e7f8dec1e199c4c6ef086c39c04241699b2362068863`. The archive here has its own digest in the parent manifest.

Unpack outside the project. In `P6-accept` run
`sha256sum --ignore-missing -c SHA256SUMS` and confirm **253** successes.
For Lean replay use a separate checkout of `0a5a96949da3c54f54bcfbfcbd982f7779b9ef7b`.
The old `recheck.py` assumes the recorded `origin/main`. If it has moved,
use the commit in `base` explicitly with `scripts/check_contribution.py`.
Do not move a remote ref back. The checks distinguish the 15 reviewed uses
from the 10 matches in the 101-name inventory and the 91 remaining candidates.
