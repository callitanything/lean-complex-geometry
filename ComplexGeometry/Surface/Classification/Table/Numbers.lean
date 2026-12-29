module

public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# The ten classes in Table 10 of BHPV, Chapter VI
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped ENat

/-- The rows of BHPV, VI, Table 10, in order. Both kinds of Kodaira
surface belong to a single row. -/
inductive SurfaceClass
  | rational
  | classVII
  | ruled
  | enriques
  | bielliptic
  | kodaira
  | k3
  | torus
  | properlyElliptic
  | generalType

namespace SurfaceClass

/-- The numerical tests needed to distinguish the rows. The final argument
is the first positive degree with a nonzero plurigenus, or zero if none
exists. It is only needed to distinguish K3 and Enriques surfaces. -/
def Matches (c : SurfaceClass) (k : WithBot ℕ∞) (b : ℕ∞) (d : ℕ) : Prop :=
  match c with
  | rational => k = ⊥ ∧ b = 0
  | classVII => k = ⊥ ∧ b = 1
  | ruled => k = ⊥ ∧ 1 < b
  | enriques => k = 0 ∧ b = 0 ∧ d = 2
  | bielliptic => k = 0 ∧ b = 2
  | kodaira => k = 0 ∧ (b = 3 ∨ b = 1)
  | k3 => k = 0 ∧ b = 0 ∧ d = 1
  | torus => k = 0 ∧ b = 4
  | properlyElliptic => k = 1
  | generalType => k = 2

private def decode (k : WithBot ℕ∞) (b : ℕ∞) (d : ℕ) : SurfaceClass :=
  if k = ⊥ then
    if b = 0 then rational else if b = 1 then classVII else ruled
  else if k = 0 then
    if b = 0 then (if d = 1 then k3 else enriques)
    else if b = 2 then bielliptic else if b = 4 then torus else kodaira
  else if k = 1 then properlyElliptic else generalType

private theorem Matches.decode_eq {c : SurfaceClass} {k : WithBot ℕ∞} {b : ℕ∞} {d : ℕ}
    (h : c.Matches k b d) : decode k b d = c := by
  cases c <;> simp only [Matches] at h
  case ruled =>
    rcases h with ⟨rfl,hb⟩
    simp [decode,hb.ne', (zero_lt_one.trans hb).ne']
  case kodaira =>
    rcases h with ⟨rfl,rfl | rfl⟩ <;> simp [decode]
  all_goals
    simp only [decode]
    simp_all

/-- In particular, no convention for triples outside the table is needed. -/
theorem Matches.unique {c c' : SurfaceClass} {k : WithBot ℕ∞} {b : ℕ∞} {d : ℕ}
    (h : c.Matches k b d) (h' : c'.Matches k b d) : c = c' :=
  h.decode_eq.symm.trans h'.decode_eq

end SurfaceClass

end ComplexGeometry
