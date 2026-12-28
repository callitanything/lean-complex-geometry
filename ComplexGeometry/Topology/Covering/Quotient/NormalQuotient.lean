module

public import ComplexGeometry.Topology.Covering.Quotient.IntermediateQuotient
public import Mathlib.Topology.Covering.Deck

/-!
# Regularity of intermediate covers for normal subgroups
-/

public section

open Function Set

namespace ComplexGeometry

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
  [MulAction G X] {p : X → Y}

/-- Normality makes the original deck transformations descend through the
intermediate quotient, hence the new deck group is fibre-transitive. -/
theorem deck_transitive_of_normal_quotient (hp : IsQuotientCoveringMap p G)
    (H : Subgroup G) [H.Normal] {f : MulAction.orbitRel.Quotient H X → Y}
    (hf : f ∘ orbitProjection H = p) :
    ∀ x y, f x = f y → ∃ g : deck f, g • x = y := by
  classical
  let : ContinuousConstSMul G X := hp.toContinuousConstSMul
  have hwd (g : G) (a b : X) (hab : orbitProjection H a = orbitProjection H b) :
      orbitProjection H (g • a) = orbitProjection H (g • b) := by
    obtain ⟨h, hh⟩ := (orbitProjection_eq_iff H).mp hab
    apply (orbitProjection_eq_iff H).2
    have hm : g * (h : G) * g⁻¹ ∈ H := Subgroup.Normal.conj_mem (h : G) h.property g
    refine ⟨⟨g * (h : G) * g⁻¹, hm⟩, ?_⟩
    simpa [Subgroup.smul_def, mul_smul] using congrArg (fun w : X ↦ g • w) hh
  let F (g : G) : MulAction.orbitRel.Quotient H X → MulAction.orbitRel.Quotient H X :=
    Quotient.lift (fun z ↦ orbitProjection H (g • z)) (fun a b hab ↦ hwd g a b (Quotient.sound hab))
  have hF (g : G) (z : X) : F g (orbitProjection H z) = orbitProjection H (g • z) := rfl
  have hcont (g : G) : Continuous (F g) := by
    apply continuous_quot_lift
    exact continuous_quot_mk.comp (continuous_const_smul g)
  have hleft (g : G) : LeftInverse (F g⁻¹) (F g) := by
    intro z
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective z
    simp only [hF, inv_smul_smul]
  have hright (g : G) : RightInverse (F g⁻¹) (F g) := by
    intro z
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective z
    simp only [hF, smul_inv_smul]
  let T (g : G) : MulAction.orbitRel.Quotient H X ≃ₜ MulAction.orbitRel.Quotient H X :=
    { toFun := F g
      invFun := F g⁻¹
      left_inv := hleft g
      right_inv := hright g
      continuous_toFun := hcont g
      continuous_invFun := hcont g⁻¹ }
  have hdeck (g : G) : T g ∈ deck f := by
    funext z
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective z
    change f (F g (orbitProjection H z)) = f (orbitProjection H z)
    rw [hF]
    have hf' (w : X) : f (orbitProjection H w) = p w := congrFun hf w
    rw [hf', hf', hp.map_smul]
  intro x y hxy
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective y
  have heq : p y = p x := by
    have hx := congrFun hf x
    have hy := congrFun hf y
    exact hy.symm.trans (hxy.symm.trans hx)
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp heq
  change g • x = y at hg
  refine ⟨⟨T g, hdeck g⟩, ?_⟩
  change F g (orbitProjection H x) = orbitProjection H y
  rw [hF, hg]

end ComplexGeometry
