module

import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantLocalLift
public import ComplexGeometry.Sheaf.InverseImage.Germ.SubsetRestriction
public import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber

/-!
# Gluing locally integral or real classes across singular fibers
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace B] {P : Type} [AddCommGroup P]

/-- A lift is required on an open tube around each fiber. In particular,
the lifts must exist on the tubes above critical values. -/
def LocallyFromCoefficients (p : C(X, B)) (k : P →+ ℂ)
    (x : holomorphicCohomology E X 1) : Prop :=
  ∀ b : B, ∃ U : Opens B, b ∈ U ∧
    ∃ y : Hs (GX (TopCat.of (Opens.comap p U)) P) 1,
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := Opens.comap p U)) 1 x =
        Sheaf.H.map (constantToHolomorphic E ↥(Opens.comap p U) k) 1 y

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {p : C(X, B)} (hp : IsProperMap p)
  (J : InjectiveResolution (GX (TopCat.of X) P))
  (hz : ∀ b : B, IsAnalyticHypersurface E (p ⁻¹' {b}))
  (hc : ∀ b : B, IsPreconnected (p ⁻¹' {b}))
  {k : P →+ ℂ} (hi : Injective k) (hr : ∀ g, (k g).im = 0)
  {x : holomorphicCohomology E X 1}

include hz hc hi hr in
/-- On compact connected hypersurface fibers the coefficient lift of a
holomorphic class is determined even on the reduced structure. -/
theorem LocallyFromCoefficients.existsUnique_section (h : LocallyFromCoefficients p k x) :
    ∃! s : S (constantImage p P 1).obj ⊤, ∀ b : B,
      holomorphicRestriction E (p ⁻¹' {b}) 1 x =
        Sheaf.H.map (constantToRestrictions E (p ⁻¹' {b}) k) 1
          (constantValue p J hp b (U := ⊤) trivial s) := by
  apply existsUnique_constantSection_of_local_lift p J hp
    (fun b y ↦ holomorphicRestriction E (p ⁻¹' {b}) 1 x =
      Sheaf.H.map (constantToRestrictions E (p ⁻¹' {b}) k) 1 y)
  · intro b y z hy hz'
    let : CompactSpace ↥(p ⁻¹' {b}) :=
      isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
    let : PreconnectedSpace ↥(p ⁻¹' {b}) := Subtype.preconnectedSpace (hc b)
    apply (hz b).injective_H_one k hi hr
    exact hy.symm.trans hz'
  · intro b
    obtain ⟨U, hb, y, hy⟩ := h b
    refine ⟨U, hb, y, ?_⟩
    intro a ha
    have hsub : p ⁻¹' {a} ⊆ (Opens.comap p U : Set X) :=
      fun z hz' ↦ show p z ∈ U from (show p z = a from hz').symm ▸ ha
    have hh := holomorphicRestriction_open (E := E) hsub 1 x
    rw [hy] at hh
    exact hh.trans ((locallyExtends_open E hsub).pullback_constant k 1 y)

end ComplexGeometry
