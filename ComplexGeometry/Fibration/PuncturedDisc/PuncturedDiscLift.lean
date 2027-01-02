module

public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Lifting a holomorphic map from the punctured disc to the upper half-plane
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.UpperDisc

theorem convex_upper : Convex ℝ (upper : Set ℂ) :=
  (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm

instance upper_contractible : ContractibleSpace upper :=
  convex_upper.contractibleSpace ⟨Complex.I, show 0 < Complex.I.im by simp⟩

instance upper_locallyPathConnected : LocallyPathConnectedSpace upper :=
  upper.isOpen.locallyPathConnectedSpace

instance disc_pathConnected : PathConnectedSpace disc :=
  onto.pathConnectedSpace covering.continuous

theorem holomorphic_proj : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ proj := by
  apply (ContMDiff.subtypeVal_comp_iff disc _).mp
  have hc : ContDiff ℂ ∞ q := Complex.contDiff_exp.comp (contDiff_id.mul contDiff_const)
  exact hc.contMDiff.comp contMDiff_subtypeVal

theorem eq_of_unit_period {T : Type*} {v : ℂ → T}
    (hv : ∀ z : ℂ, 0 < z.im → v (z + 1) = v z)
    (x y : upper) (h : proj x = proj y) : v x.val = v y.val := by
  let w (z : ℂ) := if 0 < z.im then v z else v 0
  have hw : Periodic w 1 := by
    intro z
    by_cases hz : 0 < z.im
    · simp [w, hz, hv z hz]
    simp [w, hz]
  obtain ⟨n, hn⟩ := (proj_eq_iff _ _).mp h
  have hh : w y.val = w x.val := by simpa [hn] using hw.int_mul n x.val
  have hx : 0 < x.val.im := x.property
  have hy : 0 < y.val.im := y.property
  simpa [w, hx, hy] using hh.symm

variable {X Y E F I K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace I] [TopologicalSpace K] [ChartedSpace I X] [ChartedSpace K Y]
  {A : ModelWithCorners ℂ E I} {D : ModelWithCorners ℂ F K} {p : X → Y}

theorem exists_lift (hp : IsCoveringMap p) (hs : Surjective p)
    (hd : IsLocalDiffeomorph A D ∞ p) {f : disc → Y} (hf : ContMDiff 𝓘(ℂ, ℂ) D ∞ f) :
    ∃ G : ℂ → X, (∀ z : ℂ, 0 < z.im → ContMDiffAt 𝓘(ℂ, ℂ) A ∞ G z) ∧
      (∀ z : upper, p (G z.val) = f (proj z)) ∧
      ∀ z : ℂ, 0 < z.im → p (G (z + 1)) = p (G z) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty upper)
  obtain ⟨y, hy⟩ := hs (f (proj x))
  obtain ⟨g, ⟨hg, _, he⟩, _⟩ := existsUnique_contMDiff_lift hp hd (hf.comp holomorphic_proj)
    (x := x) hy
  let i : upper → ℂ := Subtype.val
  let e := invFun i
  have hl : LeftInverse e i := leftInverse_invFun Subtype.val_injective
  let G := g ∘ e
  have heq (z : upper) : p (G z.val) = f (proj z) :=
    (congrArg (p ∘ g) (hl z)).trans (congrFun he z)
  refine ⟨G, fun z hz ↦ ?_, heq, fun z hz ↦ ?_⟩
  · have hu : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ e z := by
      apply (ContMDiffAt.subtypeVal_comp_iff upper e z).mp
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [upper.isOpen.mem_nhds (show z ∈ upper from hz)] with w hw
      exact invFun_eq ⟨⟨w, hw⟩, rfl⟩
    exact hg.contMDiffAt.comp z hu
  let t : upper := ⟨z, hz⟩
  let s : upper := ⟨z + 1, show 0 < (z + 1).im by simpa using hz⟩
  exact (heq s).trans ((congrArg f (show proj s = proj t from Subtype.ext
    (q_add_one z))).trans (heq t).symm)

end ComplexGeometry.UpperDisc
