module

public import ComplexGeometry.Fibration.Plane.PuncturedPlane
public import ComplexGeometry.Fibration.Plane.PunctureChart

/-!
# Betti number and integral first homology of a punctured sphere
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {S : Set RiemannSphere} (hs : S.Finite) (hn : S.Nonempty)
include hs hn

theorem firstBettiNumber_punctured_sphere :
    firstBettiNumber ↥(Sᶜ : Set RiemannSphere) = ((Nat.card S - 1 : ℕ) : ℕ∞) := by
  obtain ⟨A, hA, hcard, ⟨e⟩⟩ := RiemannSphere.exists_punctured_plane hs hn
  rw [firstBettiNumber_eq_of_homeomorph _ ⟨e⟩, firstBettiNumber_punctured_plane hA, hcard]
  simp

theorem nonempty_basis_punctured_sphere :
    Nonempty (Module.Basis (Fin (Nat.card S - 1)) ℤ (FirstHomology ↥(Sᶜ : Set RiemannSphere))) := by
  classical
  obtain ⟨A, hA, hcard, ⟨e⟩⟩ := RiemannSphere.exists_punctured_plane hs hn
  let : Finite A := hA.to_subtype
  obtain ⟨b⟩ := nonempty_basis_punctured_plane hA
  have hncard : Nat.card A = Nat.card S - 1 := by omega
  exact ⟨(b.map (FirstHomology.homeomorphEquiv e.symm).toIntLinearEquiv).reindex
    ((Finite.equivFin A).trans (finCongr hncard))⟩

end ComplexGeometry
