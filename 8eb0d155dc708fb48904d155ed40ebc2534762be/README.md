# Display check for the homepage and errata

The [documentation review and logs](../618b71b62787d45ae313a9860275edde3a96647c/README.md) apply to the preceding source. On that revision GitHub marked 90 of 91 expressions as mathematics. The power in the De Lellis–Spadaro homogeneity discussion was inside the clickable label. The rendered source also lost the backslashes in TeX thin spaces in the torus metric and Huisken identity. The local Markdown preview had missed those differences.

The follow-up changes the link label to “outer trace”, moves the power into running text, and uses named TeX commands for the spacing and comparisons. Reversing these substitutions reproduced all four reviewed files byte for byte. No Lean example, mathematical hypothesis, dependency or link destination changed.

The local GitHub-flavored Markdown and KaTeX checks again resolved all page links and inbound references. [MathJax 3.2.2](mathjax.log) processed the 91 expressions without an error node. The [desktop and phone check](layout.log) used the same layout as the preceding review. A server-side comparison can be repeated by counting the `math-renderer` elements in the GitHub article for each file at the source revision, stripping the TeX delimiters and comparing the expressions in order.
