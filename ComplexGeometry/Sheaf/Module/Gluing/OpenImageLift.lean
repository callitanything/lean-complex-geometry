module

public import ComplexGeometry.Sheaf.Open.Restriction.RestrictedSections

/-!
# Local lifts and evaluation of a factorization on an open subspace
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {X : Type} [TopologicalSpace X] {A : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {P M N : SheafOfModules.{0} A} {U V : Opens X} {x : X}
  {f : P ⟶ M} {g : P ⟶ N}

/-- An epimorphism on an open subspace lifts ambient sections locally
at every point of that open. -/
theorem lift_of_epi_restrict (h : Epi ((resF U _).map f)) (hu : x ∈ U)
    (hv : x ∈ V) (s : Sec M V) :
    ∃ (W : Opens X) (i : W ≤ V), W ≤ U ∧ x ∈ W ∧
      ∃ t : Sec P W, action f W t = rst M i s := by
  obtain ⟨W,i,hw,t,ht⟩ := epi_lifts _ h (down U V)
    (rst M (Stein.Open.cut U V) s) ⟨x,hu⟩ hv
  refine ⟨up U W, (up_mono U i).trans (Stein.Open.cut U V), up_le U,
    ⟨⟨x,hu⟩,hw,rfl⟩,t,?_⟩
  exact ht.trans (rst_rst M (up_mono U i) (Stein.Open.cut U V) s)

theorem onSections_of_factor {a : restrict U M ⟶ restrict U N}
    (ha : (resF U _).map f ≫ a = (resF U _).map g)
    (i : V ≤ U) (t : Sec P V) :
    onSections a i (action f V t) = action g V t := by
  rw [← onSections_global f i, ← onSections_comp, ha, onSections_global]

end OpenImage

end ComplexGeometry
