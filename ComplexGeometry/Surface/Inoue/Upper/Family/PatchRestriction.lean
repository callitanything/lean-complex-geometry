module

public import ComplexGeometry.Surface.Inoue.Upper.Family.Patch
public import ComplexGeometry.Topology.Covering.Lift.ParameterRestriction
public import ComplexGeometry.Manifold.Open.OpenInclusion
public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyCover
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
public import ComplexGeometry.Surface.Inoue.Upper.Height

/-!
# Restricting a local covering presentation and recovering its ambient map
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I} {π : C(X, B)}

local notation "J" => (ModelWithCorners.prod 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ))

namespace UpperPatch

variable (P : UpperPatch C π)

theorem isUpperFamilyCover : IsUpperFamilyCover C P.toBase P.cover where
  onto x := by
    obtain ⟨z, hz⟩ := P.onto x.val x.property
    exact ⟨z, Subtype.ext hz⟩
  covering := isCoveringMap_codRestrict (π := π) P.covering P.mem
  chart := isLocalDiffeomorph_of_lift_models (isLocalDiffeomorph_openVal C P.region)
    P.chart (P.chart.contMDiff.continuous.subtype_mk P.mem) rfl
  over z := Subtype.ext (P.over z)
  orbits b := by
    obtain ⟨H, he, ho⟩ := P.orbits b
    exact ⟨H, he, fun x y ↦ Subtype.ext_iff.trans (ho x y)⟩

def restrict {V : Opens B} (h : V ≤ P.base) : UpperPatch C π where
  base := V
  p := P.p ∘ P.includeBase h
  onto := P.onto_includeBase h
  covering := isCoveringMapOn_openInclusion π.continuous P.covering P.over h
  chart z := (isLocalDiffeomorph_prod_openInclusion (Y := InouePlane) 𝓘(ℂ, ℂ)
    𝓘(ℂ, ℂ × ℂ) h z).comp _ _ (P.chart _)
  over z := P.over (P.includeBase h z)
  orbits b := P.orbits ⟨_, h b.property⟩

end UpperPatch

end ComplexGeometry
