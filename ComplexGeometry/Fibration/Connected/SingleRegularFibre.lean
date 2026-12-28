module

public import ComplexGeometry.Manifold.Modification.ProperDominant
public import ComplexGeometry.Fibration.LocalProduct.RegularHomeomorph
public import ComplexGeometry.Fibration.Curve.ProperHomology

/-!
# Testing surjectivity and connectedness on one regular fibre

There is no global surjectivity hypothesis. The tested fibre must be
nonempty, which is part of the definition of a connected subset.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {X B : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] [T2Space B]
  {f : X → B} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (hp : IsProperMap f)

variable [PreconnectedSpace B] {b : B}
  (hb : ∀ x, f x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x))
  (hconn : IsConnected (f ⁻¹' {b}))

include hf hp hb

theorem surjective_of_nonempty_regularFibre (hne : (f ⁻¹' {b}).Nonempty) : Surjective f := by
  obtain ⟨x,hx⟩ := hne
  exact surjective_of_proper_regularPoint hf hp (hb x hx)

include hconn

theorem isConnected_of_regularFibres (c : B)
    (hc : ∀ x, f x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    IsConnected (f ⁻¹' {c}) := by
  obtain ⟨g⟩ := homeomorphic_regularFibres hf hp
    (surjective_of_nonempty_regularFibre hf hp hb hconn.nonempty) hb hc
  rw [isConnected_iff_connectedSpace, ← g.connectedSpace_iff]
  exact isConnected_iff_connectedSpace.mp hconn

theorem isPathConnected_fibre_of_one_regularFibre [PreconnectedSpace X] (c : B) :
    IsPathConnected (f ⁻¹' {c}) :=
  isPathConnected_fibre_proper hf hp (surjective_of_nonempty_regularFibre hf hp hb hconn.nonempty)
    (fun y hy ↦ (isConnected_of_regularFibres hf hp hb hconn y hy).isPreconnected) c

theorem surjective_fundamentalGroup_map_of_one_regularFibre [PreconnectedSpace X] (x : X) :
    Surjective (FundamentalGroup.map (⟨f,hf.continuous⟩ : C(X,B)) x) :=
  surjective_fundamentalGroup_map_proper hf hp
    (surjective_of_nonempty_regularFibre hf hp hb hconn.nonempty)
    (fun y hy ↦ (isConnected_of_regularFibres hf hp hb hconn y hy).isPreconnected) x

theorem surjective_firstHomology_map_of_one_regularFibre [PreconnectedSpace X] :
    Surjective (FirstHomology.map (⟨f,hf.continuous⟩ : C(X,B))) := by
  let : ConnectedSpace X := ⟨hconn.nonempty.to_subtype.map Subtype.val⟩
  exact surjective_firstHomology_map_proper hf hp
    (surjective_of_nonempty_regularFibre hf hp hb hconn.nonempty)
    (fun y hy ↦ (isConnected_of_regularFibres hf hp hb hconn y hy).isPreconnected)

theorem firstBettiNumber_le_of_one_regularFibre [PreconnectedSpace X] :
    firstBettiNumber B ≤ firstBettiNumber X :=
  firstBettiNumber_le_of_surjective_firstHomology
    (surjective_firstHomology_map_of_one_regularFibre hf hp hb hconn)

end ComplexGeometry
