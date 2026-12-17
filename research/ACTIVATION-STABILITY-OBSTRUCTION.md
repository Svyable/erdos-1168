# A concrete obstruction to monotone activation schedules

Status: Lean candidate, independent replay pending. This is a limitation of
the robust row-selection construction, not a solution of the partition
problem or an original-priority claim.

Let κ=ℵ_(ω+1), let |X_n|<κ, and let each P(β,n)⊆X_n be nonempty.
Suppose for every n and x∈X_n there is a stage t such that membership of
x in P(β,n) is constant from t onward. By regularity of κ, all these stages
at coordinate n are bounded by a single ordinal t_n<κ. Thus P(β,n) is
constant for β≥t_n (one can choose a strict bound). Take a point f(n)
from the common tail set. The countably many t_n are themselves bounded
in κ. Hence f belongs to every allowed product on a tail of κ.

Consequently a robust row-selection witness is impossible: select f on
this tail, fill earlier vertices arbitrarily, and every irreflexive local
graph is edge-free there. The tail has cardinal κ by regularity.

An immediate special case is that for each n the allowed sets are
eventually decreasing by inclusion as β increases. For each point,
either it stays in every set from the start of monotonicity, or the first
chosen exclusion persists forever. No uniform start across coordinates
is needed. The same reasoning handles eventual increasing families
(at paper level), or any scheme in which every point has bounded
membership changes. In particular a globally cumulative activation
schedule on small alphabets cannot produce a robust witness by simply
adding more envelopes forever. If local nonemptiness is preserved, a
common row survives. The earlier per-vertex re-enumeration of active
labels is not globally cumulative and is not ruled out.

## What this means for the next construction

For robustness with small alphabets, there must be some coordinate
and value whose membership does not eventually stabilize. Equivalently,
on a regular κ the set of vertices permitting that value and its
complement are both unbounded. The local choice mechanism must permit
genuine recurrence or reactivation rather than only cumulative exclusion.
This is a necessary condition, not sufficient: a single oscillating
coordinate does not itself guarantee that independent boxes are blocked.

The obstruction does not rule out carefully coordinated selection of a
particular row family even from stable allowed sets. It applies to the
stronger guarantee that every allowed selection succeeds, which is the
focus of PR #44. No new unconditional arithmetic regime is claimed.

Three theorem targets, one definition target, a dedicated Mathlib-only
Challenge and independent replay. No local Lean execution. See the
existing activation-box and rowwise-box notes and Garti–Hayut–Shelah,
[On a problem of Erdős and Hajnal](https://arxiv.org/abs/2502.16625).
No external submission.
