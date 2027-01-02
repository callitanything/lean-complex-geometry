module

import ComplexGeometry.Divisor.Meridian.PrincipalMeridians
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.Complex.Basic
import ComplexGeometry.LineBundle.Chern.Operations
import Mathlib.Algebra.CharZero.Infinite

/-!
# First homology of the plane with finitely many punctures
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {A : Set ℂ}

/-- The meridians around finitely many punctures of the plane give
an integral homology basis indexed by the punctures. -/
theorem nonempty_basis_punctured_plane (ha : A.Finite) :
    Nonempty (Module.Basis A ℤ (FirstHomology ↥(Aᶜ : Set ℂ))) := by
  classical
  let : Finite A := ha.to_subtype
  let L : A → LineCocycle ℂ ℂ Unit := fun _ ↦ LineCocycle.trivial ℂ ℂ
  let s : ∀ i, (L i).sections := fun i ↦
    ⟨fun z ↦ z - i.val, mem_trivial_sections_iff.mpr (contMDiff_id.sub contMDiff_const)⟩
  let V : Opens ℂ := ⟨Aᶜ, ha.isClosed.isOpen_compl⟩
  have hlocus (i : A) : transverseLocus L s i = {i.val} := by
    ext z
    constructor
    · intro hz
      have hzero := eq_zero_of_mem_transverseLocus hz
      change z - i.val = 0 at hzero
      simpa only [mem_singleton_iff, sub_eq_zero] using hzero
    · intro hz
      have hz' : z = i.val := mem_singleton_iff.mp hz
      subst z
      refine ⟨?_, fun t : ℂ ↦ t + i.val, by simp, ?_, ?_⟩
      · intro j hji
        change i.val - j.val ≠ 0
        exact sub_ne_zero.mpr (fun he ↦ hji (Subtype.ext he.symm))
      · exact (contMDiff_id.add contMDiff_const).contMDiffAt
      · change curveOrderAt (fun t : ℂ ↦ 1 * ((t + i.val) - i.val)) 0 = 1
        simp only [one_mul, add_sub_cancel_right, curveOrderAt_model]
        exact (analyticAt_id (𝕜 := ℂ)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl (by simp)
  have hv (z : ℂ) : z ∈ V ↔ ∀ i, (s i).val z ≠ 0 := by
    change z ∉ A ↔ ∀ i : A, z - i.val ≠ 0
    constructor
    · intro hz i hzero
      exact hz ((sub_eq_zero.mp hzero) ▸ i.property)
    · intro hz hzA
      exact hz ⟨z,hzA⟩ (sub_self z)
  have hn : (V : Set ℂ).Nonempty := by
    obtain ⟨z, hz⟩ := ha.exists_notMem
    exact ⟨z,hz⟩
  have hc (i : A) : IsConnected (transverseLocus L s i) := by
    rw [hlocus]
    exact isConnected_singleton
  have hd : (V : Set ℂ)ᶜ ⊆ closure (⋃ i, transverseLocus L s i) := by
    intro z hz
    have hzA : z ∈ A := by simpa [V] using hz
    exact subset_closure (mem_iUnion.mpr ⟨⟨z,hzA⟩, by rw [hlocus]; rfl⟩)
  let : Subsingleton (FirstHomology ℂ) := subsingleton_firstHomology_of_simplyConnected ℂ
  obtain ⟨b, hb⟩ := exists_basis_transverseMeridians_of_firstChern_eq_zero
    (L := L) (s := s) hv hn hc hd (fun i ↦ firstChern_trivial ℂ ℂ)
  exact ⟨b⟩

theorem firstBettiNumber_punctured_plane (ha : A.Finite) :
    firstBettiNumber ↥(Aᶜ : Set ℂ) = (Nat.card A : ℕ∞) := by
  let : Finite A := ha.to_subtype
  obtain ⟨b⟩ := nonempty_basis_punctured_plane ha
  change Cardinal.toENat (Module.rank ℤ (FirstHomology ↥(Aᶜ : Set ℂ))) = (Nat.card A : ℕ∞)
  have hr := b.mk_eq_rank
  simp only [Cardinal.lift_id] at hr
  rw [← hr]
  simp only [Cardinal.toENat_mk, ENat.card_eq_coe_natCard]

end ComplexGeometry
