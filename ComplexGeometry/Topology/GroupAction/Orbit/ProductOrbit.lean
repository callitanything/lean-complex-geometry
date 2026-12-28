module

public import ComplexGeometry.Manifold.Quotient.FreeQuotient

/-!
# Equivariant reduction of a family of actions to a constant action
-/

public section

open Function

namespace ComplexGeometry

theorem product_orbit_of_conjugacy {G H X T : Type*} [Group G] [Group H]
    [TopologicalSpace X] [TopologicalSpace T] [MulAction G X] [MulAction H (X × T)]
    [ContinuousConstSMul G X] [IsCancelSMul G X] [ProperlyDiscontinuousSMul G X]
    (e : H ≃* G) (a : X × T ≃ₜ X × T)
    (ha : ∀ (g : H) (z : X × T), a (g • z) = (e g • (a z).1, (a z).2)) :
    IsCancelSMul H (X × T) ∧ ProperlyDiscontinuousSMul H (X × T) ∧
      ∃ f : MulAction.orbitRel.Quotient H (X × T) ≃ₜ MulAction.orbitRel.Quotient G X × T,
        ∀ z, f (orbitProjection H z) = (orbitProjection G (a z).1, (a z).2) := by
  classical
  have hfree : IsCancelSMul H (X × T) := by
    constructor
    intro g h z he
    apply e.injective
    apply IsCancelSMul.right_cancel _ _ (a z).1
    have hh := congrArg (fun w : X × T => (a w).1) he
    simpa [ha] using hh
  have hproper : ProperlyDiscontinuousSMul H (X × T) := by
    constructor
    intro K L hK hL
    let K' : Set X := Prod.fst '' (a '' K)
    let L' : Set X := Prod.fst '' (a '' L)
    have hK' : IsCompact K' := (hK.image a.continuous).image continuous_fst
    have hL' : IsCompact L' := (hL.image a.continuous).image continuous_fst
    have hfin := finite_disjoint_inter_image (Γ := G) hK' hL'
    apply (hfin.preimage e.injective.injOn).subset
    intro g hg
    obtain ⟨_, ⟨z, hz, heq⟩, hw⟩ := hg
    refine ⟨(a (g • z)).1, ⟨(a z).1, ⟨a z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · exact (congrArg Prod.fst (ha g z)).symm
    · exact ⟨a (g • z), ⟨g • z, by simpa [← heq] using hw, rfl⟩, rfl⟩
  let : ContinuousConstSMul H (X × T) := ⟨fun g => by
    have heq : (fun z => g • z) = a.symm ∘ (fun z : X × T => (e g • z.1, z.2)) ∘ a := by
      funext z
      simp [← ha]
    rw [heq]
    exact a.symm.continuous.comp (((continuous_const_smul (e g)).comp continuous_fst).prodMk
      continuous_snd |>.comp a.continuous)⟩
  let : IsCancelSMul H (X × T) := hfree
  let Φ : X × T → MulAction.orbitRel.Quotient G X × T := fun z =>
    (orbitProjection G (a z).1, (a z).2)
  have hΦ : Continuous Φ := (continuous_quot_mk.comp (continuous_fst.comp a.continuous)).prodMk
    (continuous_snd.comp a.continuous)
  have hopenΦ : IsOpenMap Φ := by
    change IsOpenMap (Prod.map (orbitProjection G) id ∘ a)
    exact (isOpenMap_quotient_mk'_mul.prodMap IsOpenMap.id).comp a.isOpenMap
  have hrel {z w : X × T} : Φ z = Φ w ↔ ∃ g : H, g • z = w := by
    constructor
    · intro hh
      have hfirst := congrArg Prod.fst hh
      have hsecond := congrArg Prod.snd hh
      obtain ⟨g, hg⟩ := (orbitProjection_eq_iff G).mp hfirst
      refine ⟨e.symm g, a.injective ?_⟩
      rw [ha, e.apply_symm_apply, hg]
      exact Prod.ext rfl hsecond
    · rintro ⟨g, rfl⟩
      dsimp [Φ]
      rw [ha]
      simp
  let F : MulAction.orbitRel.Quotient H (X × T) → MulAction.orbitRel.Quotient G X × T :=
    Quotient.lift Φ (by
      intro z w hh
      apply hrel.mpr
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hh)
      exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩)
  have hF : Bijective F := by
    constructor
    · intro x y hxy
      obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨w, rfl⟩ := Quotient.mk_surjective y
      apply Quotient.sound
      apply MulAction.orbitRel_apply.mpr
      obtain ⟨g, hg⟩ := hrel.mp hxy
      exact MulAction.mem_orbit_iff.mpr ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
    · rintro ⟨q, t⟩
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
      refine ⟨orbitProjection H (a.symm (x, t)), ?_⟩
      simp [F, Φ]
  have hFc : Continuous F := by
    apply continuous_quot_lift
    exact hΦ
  have hFo : IsOpenMap F := by
    apply IsOpenMap.of_comp continuous_quot_mk Quotient.mk_surjective
    exact hopenΦ
  exact ⟨hfree, hproper, ⟨(Equiv.ofBijective F hF).toHomeomorphOfContinuousOpen hFc hFo,
    fun z => rfl⟩⟩

end ComplexGeometry
