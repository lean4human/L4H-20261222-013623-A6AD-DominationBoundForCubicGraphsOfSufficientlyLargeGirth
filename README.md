# A domination bound for cubic graphs of sufficiently large girth

## Original statement

There is an integer $g_0\ge 0$ such that every finite simple cubic graph on $n$ vertices with girth at least $g_0$ has a dominating set of size at most $0.2999n$.

## Source or original work

The Garden cites Daniel Král’, Petr Škoda and Jan Volec. Their first theorem gives a stronger leading coefficient with an error term that decreases relative to the order as the girth grows. The target records the rounded bound in the post.

## Definitions and assumptions

Girth is the minimum cycle length, taken to be infinite for an acyclic graph. Every vertex has degree three. Each vertex outside the set has a neighbor in the set. The threshold is uniform over all graph orders.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Domination in cubic graphs

https://www.openproblemgarden.org/op/domination_in_cubic_graphs

Paper 6b2827cccd5ecce90f91e5a2 / 6 / root

SHA-256: 6937c2ca21dd33e433464a5aecadfa3742c0f3d5564f74728a689b323ad933bf

Open Problem Garden 37038, Discussion, sentence citing [KSV]

If the girth of $ G $ is sufficiently large, then $ \gamma(G)\leq 0.2999|G| $ [KSV].
