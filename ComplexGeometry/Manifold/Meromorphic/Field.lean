module

public import ComplexGeometry.Manifold.Meromorphic.Basic
import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# The meromorphic function field of a connected complex manifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x a : M} {f g : M → ℂ}

namespace meromorphicFunctions

open MeromorphicFunction holomorphicGerms

/-- The zero set here is the set of zero germs. A zero of a
nonconstant holomorphic representative need not belong to this set. -/
theorem isClopen_zero_germs (u : meromorphicFunctions E M) :
    IsClopen {y | u.val y = 0} := by
  constructor
  · apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨f, g, h⟩ := exists_representatives u x
    have hf := h.self_of_nhds.choose
    have hn : ofFun hf ≠ 0 :=
      (ofFun_eq_zero_iff hf).not.mpr (h.self_of_nhds.zero_iff.not.mp hx)
    filter_upwards [h, eventually_ne_zero_ofFun hf hn] with y hy hny
    obtain ⟨hfy, hny⟩ := hny
    exact hy.zero_iff.not.mpr ((ofFun_eq_zero_iff hfy).not.mp hny)
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨f, g, h⟩ := exists_representatives u x
    have hn := h.self_of_nhds.zero_iff.mp hx
    filter_upwards [h, eventually_eventually_nhds.mpr hn] with y hy hny
    exact hy.zero_iff.mpr hny

section

variable [PreconnectedSpace M]

theorem eq_zero_of_germ_eq_zero {u : meromorphicFunctions E M} (hu : u.val x = 0) :
    u = 0 := by
  have he := (isClopen_zero_germs u).eq_univ ⟨x, hu⟩
  exact Subtype.ext (funext (eq_univ_iff_forall.mp he))

theorem injective_germ (x : M) : Injective (germ E x) := by
  intro u v h
  apply sub_eq_zero.mp
  apply eq_zero_of_germ_eq_zero (x := x)
  change germ E x (u - v) = 0
  rw [map_sub, h, sub_self]

theorem ne_zero_germ {u : meromorphicFunctions E M} (hu : u ≠ 0) (x : M) :
    u.val x ≠ 0 := fun h ↦ hu (eq_zero_of_germ_eq_zero h)

theorem inv_mem_of_ne_zero {u : meromorphicFunctions E M} (hu : u ≠ 0) :
    u.val⁻¹ ∈ meromorphicFunctions E M := by
  intro x
  obtain ⟨f, g, h⟩ := exists_representatives u x
  exact ⟨g, f, h.mono fun y hy ↦ hy.inv (ne_zero_germ hu y)⟩

theorem isUnit_of_ne_zero {u : meromorphicFunctions E M} (hu : u ≠ 0) : IsUnit u := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, inv_mem_of_ne_zero hu⟩, ?_⟩
  apply Subtype.ext
  funext y
  exact mul_inv_cancel₀ (ne_zero_germ hu y)

end

instance instNontrivial [Nonempty M] : Nontrivial (meromorphicFunctions E M) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  refine ⟨0, 1, fun h ↦ ?_⟩
  have he := congrArg (germ E x) h
  rw [map_zero, map_one] at he
  exact zero_ne_one he

/-- Connectedness is required for inversion by exchanging the local
numerator and denominator. Nonemptiness separates zero and one. -/
instance instField [ConnectedSpace M] : Field (meromorphicFunctions E M) :=
  Field.ofIsUnitOrEqZero (fun _ ↦ or_iff_not_imp_right.mpr isUnit_of_ne_zero)

end meromorphicFunctions

end ComplexGeometry
