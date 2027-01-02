module

import ComplexGeometry.Curve.Branch.BranchAxes
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Curve.Normalization.Defect.EqualValues
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Normalization.Branch.DoubleBranches
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Ordinary double points on reduced curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) {x : X}
  [FiniteDimensional ℂ E] [T2Space X] {S : Set X}

/-- Local analytic coordinates identifying the reduced set with the union
of the two coordinate axes, with the chosen point at their intersection. -/
def IsOrdinaryDoublePointAt (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (S : Set X) (x : X) : Prop :=
  ∃ u : X → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ u x ∧
    u x = 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ (u y).1 = 0 ∨ (u y).2 = 0

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (he : ∀ x, ExtendsEqualValues h.holomorphic x)

include d he

omit [T2Space X] in
theorem node_of_two_branches {b c : B} (hb : i b = x) (hc : i c = x) (hn : b ≠ c) :
    IsOrdinaryDoublePointAt E S x := by
  obtain ⟨f,hf⟩ := (he x).exists_branch_coordinate h.holomorphic hb hc hn
  obtain ⟨g,hg⟩ := (he x).exists_branch_coordinate h.holomorphic hc hb hn.symm
  have hp := h.fiber_eq_pair_of_ne d he (hb.trans hc.symm) hn
  rw [hb] at hp
  refine ⟨fun y ↦ (f y,g y),hf.localDiffeomorph h.holomorphic hg d,
    Prod.ext hf.2.2.2.1 hg.2.2.2.1,?_⟩
  have ha := hf.axes h.holomorphic hg d h.proper.isClosedMap hp
  rwa [h.range_eq] at ha

theorem smooth_or_node (hx : x ∈ S) :
    IsHolomorphicSliceAt ℂ ℂ E S x ∨ IsOrdinaryDoublePointAt E S x := by
  by_cases hs : IsHolomorphicSliceAt ℂ ℂ E S x
  · exact Or.inl hs
  obtain ⟨b,rfl⟩ := h.exists_point hx
  obtain ⟨c,⟨hc,hcb⟩,_⟩ := h.existsUnique_partner d he hs
  exact Or.inr (h.node_of_two_branches d he rfl hc hcb.symm)

end IsCurveNormalization

end ComplexGeometry
