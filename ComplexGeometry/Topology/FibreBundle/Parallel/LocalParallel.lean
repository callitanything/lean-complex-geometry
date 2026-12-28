module

public import ComplexGeometry.Topology.FibreBundle.Parallel.ParallelExtension
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Local realization by classes on tubes implies parallel transport
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace RationalCohomology unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X, B)} {U : Opens B} {n : ℕ}

theorem mem_parallelFibreClasses_of_locally_restrictToFibres
    {c : ∀ a : U, RationalCohomology ↥(p ⁻¹' {a.val}) n}
    (h : ∀ b : U, ∃ (V : Opens B) (e : V ≤ U), b.val ∈ V ∧
      ∃ α : RationalCohomology ↥(p ⁻¹' (V : Set B)) n,
        ∀ a : V, restrictToFibres p V n α a = c ⟨a.val, e a.property⟩) :
    c ∈ parallelFibreClasses p U n := by
  classical
  apply mem_parallelFibreClasses_iff.mpr
  intro a b γ T
  let F := ↥(p ⁻¹' {a.val})
  let g (t : I) : C(F, ↥(p ⁻¹' {(γ t).val})) :=
    ⟨fun x ↦ ⟨T.lift (t, x), T.over t x⟩,
      (T.lift.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let f (t : I) : RationalCohomology F n := pullback (g t) n (c (γ t))
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_exists_open]
    intro t
    obtain ⟨V, e, htV, α, hα⟩ := h (γ t)
    let W : Set I := {s | (γ s).val ∈ V}
    have ho : IsOpen W := V.isOpen.preimage (continuous_subtypeVal.comp γ.continuous)
    have ht : t ∈ W := htV
    refine ⟨pathComponentIn W t, ho.pathComponentIn t, mem_pathComponentIn_self ht, ?_⟩
    intro s hs
    have hj : JoinedIn W t s := hs
    let δ := hj.somePath
    let vt : V := ⟨(γ t).val, ht⟩
    let vs : V := ⟨(γ s).val, (show s ∈ W from pathComponentIn_subset hs)⟩
    let ft : C(F, ↥(p ⁻¹' (V : Set B))) := (inclusionInTube p vt).comp (g t)
    let fs : C(F, ↥(p ⁻¹' (V : Set B))) := (inclusionInTube p vs).comp (g s)
    have hh : ft.Homotopic fs := by
      refine ⟨⟨⟨fun z ↦ ⟨T.lift (δ z.1, z.2), ?_⟩, ?_⟩, ?_, ?_⟩⟩
      · change p (T.lift (δ z.1, z.2)) ∈ V
        rw [T.over]
        exact hj.somePath_mem _
      · exact (T.lift.continuous.comp
          ((δ.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
      · intro x
        apply Subtype.ext
        change T.lift (δ 0, x) = T.lift (t, x)
        rw [δ.source]
      · intro x
        apply Subtype.ext
        change T.lift (δ 1, x) = T.lift (s, x)
        rw [δ.target]
    have hp := congrArg (fun q ↦ q α) (pullback_eq_of_homotopic hh n)
    change pullback ft n α = pullback fs n α at hp
    change pullback (g s) n (c (γ s)) = pullback (g t) n (c (γ t))
    rw [← hα vs, ← hα vt]
    change pullback (g s) n (pullback (inclusionInTube p vs) n α) =
      pullback (g t) n (pullback (inclusionInTube p vt) n α)
    change pullback ((inclusionInTube p vt).comp (g t)) n α =
      pullback ((inclusionInTube p vs).comp (g s)) n α at hp
    rw [← pullback_comp_apply, ← pullback_comp_apply] at hp
    exact hp.symm
  have h01 := hf.apply_eq_of_preconnectedSpace 0 1
  have h0 : ∀ (u : U) (e : u = a) (m : C(F, ↥(p ⁻¹' {u.val}))),
      (∀ x, (m x).val = x.val) → pullback m n (c u) = c a := by
    intro u e m hm
    subst u
    have hm' : m = ContinuousMap.id F := by
      ext x
      exact hm x
    rw [hm', pullback_id]
    rfl
  have h1 : ∀ (u : U) (e : u = b) (m : C(F, ↥(p ⁻¹' {u.val}))),
      (∀ x, (m x).val = T.lift (1, x)) →
      pullback m n (c u) = pullback T.last n (c b) := by
    intro u e m hm
    subst u
    have hm' : m = T.last := by
      ext x
      exact hm x
    rw [hm']
  have hs0 : f 0 = c a := h0 (γ 0) γ.source (g 0) T.start
  have hs1 : f 1 = pullback T.last n (c b) := h1 (γ 1) γ.target (g 1) (fun _ ↦ rfl)
  rw [hs0, hs1] at h01
  exact h01.symm

end ComplexGeometry
