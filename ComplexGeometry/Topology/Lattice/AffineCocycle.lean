module

import ComplexGeometry.Algebra.Lattice.Complex.PlaneCocycle
import ComplexGeometry.Topology.Lattice.LatticeCocycle
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Straightening a continuous lattice cocycle modulo a discrete subgroup
-/

public section

open Set

namespace ComplexGeometry

variable {B F : Submodule ℤ ℂ} [DiscreteTopology B] [IsZLattice ℝ B] [DiscreteTopology F]

theorem exists_affine_lattice_correction (a : B → ℂ → ℂ) (ha : ∀ u, Continuous (a u))
    (hk : ∀ (u v : B) z, a u (z + v) + a v z - a (u + v) z ∈ F) :
    ∃ (b : ℂ → ℂ) (c : ℂ) (q : B → ℂ), Continuous b ∧
      ∀ (u : B) z, b (z + u) + (c * star (u : ℂ) * z + q u) = b z + a u z := by
  let k := fun u v : B ↦ a u v + a v 0 - a (u + v) 0
  have he (u v : B) (z : ℂ) : a u (z + v) + a v z - a (u + v) z = k u v := by
    let g := fun z : ℂ ↦ (⟨_, hk u v z⟩ : F)
    have hg : Continuous g := (((ha u).comp (continuous_id.add_const _)).add
      (ha v) |>.sub (ha _)).subtype_mk _
    have hh := (isPreconnected_univ.image g hg.continuousOn).subsingleton
      ⟨z, mem_univ _, rfl⟩ ⟨0, mem_univ _, rfl⟩
    simpa only [g, k, zero_add] using congrArg Subtype.val hh
  have hc (u v w : B) : k u v + k (u + v) w = k v w + k u (v + w) := by
    rw [← he u v w, ← he (u + v) w 0, ← he v w 0, ← he u (v + w) 0]
    simp only [zero_add, Submodule.coe_add, add_assoc]
    rw [add_comm (w : ℂ) (v : ℂ)]
    ring
  obtain ⟨c, q, hq⟩ := exists_affine_representative k hc
  let d := fun (u : B) (z : ℂ) ↦ a u z - (c * star (u : ℂ) * z + q u)
  have hd (u : B) : Continuous (d u) := (ha u).sub (by fun_prop)
  have hadd (u v : B) (z : ℂ) : d (u + v) z = d u (z + v) + d v z := by
    have e := he u v z
    rw [hq] at e
    simp only [d, Submodule.coe_add, star_add]
    linear_combination -e
  obtain ⟨b, hb, heq⟩ := exists_continuous_lattice_primitive B d hd hadd
  refine ⟨b, c, q, hb, fun u z ↦ ?_⟩
  rw [heq]
  unfold d
  ring

end ComplexGeometry
