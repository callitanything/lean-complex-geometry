module

public import ComplexGeometry.Manifold.Topology.RealEmbedding
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import ComplexGeometry.Manifold.Chart.CoordinateBall
public import Mathlib.Analysis.Convex.Contractible

/-!
# A neighbourhood homotopy equivalence for a complex submanifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]

theorem exists_homotopyEquiv_range [T2Space X] [SecondCountableTopology X] {i : Y → X}
    (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))
    {W : Set X} (hw : IsOpen W) (hs : range i ⊆ W) :
    ∃ U : Set X, IsOpen U ∧ range i ⊆ U ∧ U ⊆ W ∧
      ∃ φ : ContinuousMap.HomotopyEquiv (range i) U, ∀ x, (φ x : X) = x := by
  let := FiniteDimensional.trans ℝ ℂ E
  let := FiniteDimensional.trans ℝ ℂ F
  let := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ,E) ∞ X)
  let := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ,F) ∞ Y)
  let j := SmoothEmbedding.ofIsSmoothEmbedding i (isSmoothEmbedding_real hi he hd)
  have hj : (j : Y → X) = i := funext fun y ↦ SmoothEmbedding.ofIsSmoothEmbedding_apply _ _ y
  obtain ⟨U,hU,hUW,e,he'⟩ := j.exists_homotopyEquiv_subset hw (by rwa [hj])
  simp only [j,SmoothEmbedding.ofIsSmoothEmbedding_apply] at he'
  let k := he.toHomeomorph
  refine ⟨U,hU,?_,hUW,k.symm.toHomotopyEquiv.trans e,?_⟩
  · rintro _ ⟨y,rfl⟩
    rw [← he' y]
    exact (e y).property
  · intro x
    exact (he' (k.symm x)).trans (congrArg Subtype.val (k.apply_symm_apply x))

theorem exists_contractible_coordinate_neighbourhood (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) ∞ X] (x : X) :
    ∃ B : Set X, x ∈ B ∧ IsOpen B ∧ ContractibleSpace B := by
  obtain ⟨U,V,hx,_,hV,⟨e⟩⟩ := exists_convex_coordinates E (W := ⊤) (b := x) (by trivial)
  let : ContractibleSpace V := hV.contractibleSpace ⟨_,(e ⟨x,hx⟩).property⟩
  exact ⟨U,hx,U.isOpen,e.toHomeomorph.contractibleSpace⟩

end ComplexGeometry
