module

import ComplexGeometry.Analysis.Disc.Root.DiscSelection
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
public import ComplexGeometry.Analysis.Disc.Trace.DiscMoments

/-!
# Lifting paths through a multiple root
-/

public section

open Set Filter Metric
open scoped Topology unitInterval

namespace ComplexGeometry

/-- At a fiber consisting of just one point, every choice of roots in
the disc is continuous, even if branches split immediately away from it. -/
theorem continuousAt_of_unique_root {A : Type*} [TopologicalSpace A]
    {F : A × ℂ → ℂ} {a : A} {c : ℂ} {r : ℝ} {g : A → ℂ}
    (h : ∀ z ∈ closedBall c r, ContinuousAt F (a,z))
    (hu : ∀ z ∈ closedBall c r, F (a,z) = 0 → z = g a)
    (hg : ∀ᶠ x in 𝓝 a, g x ∈ closedBall c r ∧ F (x,g x) = 0) : ContinuousAt g a := by
  apply tendsto_def.mpr
  intro V hv
  obtain ⟨U, huv, ho, ha⟩ := _root_.mem_nhds_iff.mp hv
  have hk := (isCompact_closedBall c r).inter_right ho.isClosed_compl
  have hn : ∀ᶠ x in 𝓝 a, ∀ z ∈ closedBall c r ∩ Uᶜ, F (x,z) ≠ 0 :=
    hk.eventually_forall_of_forall_eventually fun z hz ↦
      (h z hz.1).eventually_ne (fun he ↦ hz.2 ((hu z hz.1 he).symm ▸ ha))
  filter_upwards [hg, hn] with x hx hx'
  exact huv (of_not_not fun he ↦ hx' (g x) ⟨hx.1, he⟩ hx.2)

private theorem contractibleSpace_punctured_unitInterval :
    ContractibleSpace ({(0 : I)}ᶜ : Set I) := by
  let e : ({(0 : I)}ᶜ : Set I) ≃ₜ Ioc (0 : ℝ) 1 :=
    { toFun t := ⟨t.val.val,
        lt_of_le_of_ne t.val.property.1 (unitInterval.coe_ne_zero.mpr t.property).symm,
        t.val.property.2⟩
      invFun t := ⟨⟨t.val, t.property.1.le, t.property.2⟩,
        unitInterval.coe_ne_zero.mp t.property.1.ne'⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  have : ContractibleSpace (Ioc (0 : ℝ) 1) :=
    (convex_Ioc (𝕜 := ℝ) _ _).contractibleSpace ⟨1, zero_lt_one, le_rfl⟩
  exact e.contractibleSpace

namespace IsWeierstrassDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : E × ℂ → ℂ} {p : I → E} {c : ℂ} {r : ℝ}
  (H : ∀ t, IsWeierstrassDisc (fun z ↦ F (p t, z)) c r)
  (hp : Continuous p) (hF : ∀ t, ∀ z ∈ closedBall c r, AnalyticAt ℂ F (p t, z))

include hp hF

/-- Prescribe the branch at the terminal point. The initial point is
allowed to be a ramification point. -/
theorem exists_path {z₀ z₁ : ℂ} (h₀ : z₀ ∈ (H 0).zeros)
    (hu : ∀ z ∈ (H 0).zeros, z = z₀) (h₁ : z₁ ∈ (H 1).zeros)
    (hc : ∀ t, t ≠ 0 → (H t).zeros.card = (H 1).zeros.card) :
    ∃ g : Path z₀ z₁, ∀ t, g t ∈ (H t).zeros := by
  let T : Set I := {0}ᶜ
  have : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace T := isOpen_compl_singleton.locallyPathConnectedSpace
  have : ContractibleSpace T := contractibleSpace_punctured_unitInterval
  let a : T := ⟨1, one_ne_zero⟩
  have h := exists_continuous_zero (p := p ∘ Subtype.val) (a := a)
    (fun t : T ↦ H t.val) (hp.comp continuous_subtypeVal) (fun t ↦ hF t.val)
    h₁ (fun t ↦ hc t.val t.property)
  obtain ⟨G, he, hh⟩ := h
  let g := fun t : I ↦ if ht : t = 0 then z₀ else G ⟨t, ht⟩
  have hzero : g 0 = z₀ := dite_eq_left rfl
  have hg (t : I) : g t ∈ (H t).zeros := by
    by_cases ht : t = 0
    · subst t
      rwa [hzero]
    rw [show g t = G ⟨t, ht⟩ from dite_eq_right ht]
    exact hh _
  have hcont : ContinuousOn g T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : T.domRestrict g = G := funext fun t ↦ dite_eq_right (show t.val ≠ 0 from t.property)
    exact heq.symm ▸ G.continuous
  have hcont' : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t = 0
    · subst t
      refine continuousAt_of_unique_root (F := fun q ↦ F (p q.1,q.2)) (c := c) (r := r)
        (fun z hz ↦ ?_) (fun z hz he' ↦ ?_)
        (Eventually.of_forall fun t ↦ (H t).mem_zeros.mp (hg t))
      · exact (hF 0 z hz).continuousAt.comp_of_eq
          (show ContinuousAt (fun q : I × ℂ ↦ (p q.1, q.2)) (0,z) from
            ((hp.comp continuous_fst).prodMk continuous_snd).continuousAt) rfl
      · exact (hu z ((H 0).mem_zeros.mpr ⟨hz, he'⟩)).trans hzero.symm
    exact hcont.continuousAt (isOpen_compl_singleton.mem_nhds ht)
  have htarget : g 1 = z₁ := (show g 1 = G a from dite_eq_right one_ne_zero).trans he
  exact ⟨⟨⟨g, hcont'⟩, hzero, htarget⟩, hg⟩

theorem zero_iff_on_path {z₀ z₁ : ℂ} {g : Path z₀ z₁} (hg : ∀ t, g t ∈ (H t).zeros)
    {G : E × ℂ → ℂ} (hG : ∀ t, ∀ z ∈ closedBall c r, ContinuousAt G (p t, z))
    {d : ℕ} (hc : ∀ t, t ≠ 0 → (H t).countNonzero (fun z ↦ G (p t,z)) = d)
    {t : I} (ht : t ≠ 0) : G (p t, g t) = 0 ↔ G (p 1, z₁) = 0 := by
  let T : Set I := {0}ᶜ
  have : ContractibleSpace T := contractibleSpace_punctured_unitInterval
  let G' : C(T, ℂ) := ⟨fun t ↦ g t.val, g.continuous.comp continuous_subtypeVal⟩
  suffices G (p t, g t) = 0 ↔ G (p 1, g 1) = 0 by rwa [g.target] at this
  exact zero_iff (p := p ∘ Subtype.val) (g := G') (G := G) (fun t : T ↦ H t.val)
    (hp.comp continuous_subtypeVal) (fun t ↦ hF t.val) (fun t ↦ hg t.val)
    (fun t ↦ hG t.val) (fun t ↦ hc t.val t.property) ⟨t,ht⟩ ⟨1,one_ne_zero⟩

end IsWeierstrassDisc

end ComplexGeometry
