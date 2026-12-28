module

public import ComplexGeometry.Manifold.Quotient.FreeQuotient
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.GroupTheory.Index

/-!
# The degree of an intermediate quotient
-/

public section

open Function Set

namespace ComplexGeometry

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
  [MulAction G X] {p : X → Y}

/-- The intermediate map for a subgroup has degree the subgroup index,
including the infinite-index case with the zero convention. -/
theorem exists_quotient_factor_of_subgroup (hp : IsQuotientCoveringMap p G) (H : Subgroup G) :
    ∃ f : MulAction.orbitRel.Quotient H X → Y, f ∘ orbitProjection H = p ∧
      Surjective f ∧ ∀ y, Nat.card {z // f z = y} = H.index := by
  classical
  let : IsCancelSMul G X := hp.isCancelSMul
  let f : MulAction.orbitRel.Quotient H X → Y := Quotient.lift p (by
    intro x y hxy
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
    rw [← hh]
    exact hp.map_smul (h : G))
  have hf (x : X) : f (orbitProjection H x) = p x := rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · funext x
    exact hf x
  · intro y
    obtain ⟨x, rfl⟩ := hp.surjective y
    exact ⟨orbitProjection H x, hf x⟩
  · intro y
    obtain ⟨x, hx⟩ := hp.surjective y
    let e : G → {z // f z = y} := fun g ↦
      ⟨orbitProjection H (g⁻¹ • x), (hf _).trans ((hp.map_smul g⁻¹).trans hx)⟩
    have he (g₁ g₂ : G) (h : QuotientGroup.leftRel H g₁ g₂) : e g₁ = e g₂ := by
      apply Subtype.ext
      apply (orbitProjection_eq_iff H).2
      have hh : g₂⁻¹ * g₁ ∈ H := by
        have := H.inv_mem ((QuotientGroup.leftRel_apply).mp h)
        simpa [mul_inv_rev] using this
      refine ⟨⟨g₂⁻¹ * g₁, hh⟩, ?_⟩
      simp [mul_smul]
    let E : G ⧸ H → {z // f z = y} := Quotient.lift e he
    have hE : Bijective E := by
      constructor
      · intro q₁ q₂ hq
        obtain ⟨g₁, rfl⟩ := Quotient.mk_surjective q₁
        obtain ⟨g₂, rfl⟩ := Quotient.mk_surjective q₂
        apply Quotient.sound
        apply QuotientGroup.leftRel_apply.mpr
        have hproj : orbitProjection H (g₁⁻¹ • x) = orbitProjection H (g₂⁻¹ • x) :=
          congrArg Subtype.val hq
        obtain ⟨h, hh⟩ := (orbitProjection_eq_iff H).mp hproj
        have hact : (h : G) * g₁⁻¹ = g₂⁻¹ := by
          apply IsCancelSMul.right_cancel _ _ x
          simpa [Subgroup.smul_def, mul_smul] using hh
        have hval : (h : G) = g₂⁻¹ * g₁ := by
          calc
            (h : G) = ((h : G) * g₁⁻¹) * g₁ := by simp
            _ = g₂⁻¹ * g₁ := by rw [hact]
        have hhmem := H.inv_mem h.property
        simpa [hval, mul_inv_rev] using hhmem
      · intro z
        obtain ⟨w, hw⟩ := Quotient.mk_surjective z.val
        have hw' : p w = y := by simpa only [← hf w, hw] using z.property
        obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hw'.trans hx.symm)
        refine ⟨Quotient.mk _ g⁻¹, ?_⟩
        apply Subtype.ext
        change orbitProjection H ((g⁻¹)⁻¹ • x) = z.val
        simpa [hg] using hw
    change Nat.card {z // f z = y} = Nat.card (G ⧸ H)
    exact (Nat.card_congr (Equiv.ofBijective E hE)).symm

end ComplexGeometry
