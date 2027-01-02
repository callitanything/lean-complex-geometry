module

public import ComplexGeometry.Surface.TorusCover.TorusTower
public import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Surface.TorusCover.TorusCoverOrder
public import ComplexGeometry.Torus.Basic
public import ComplexGeometry.Torus.Deck
public import ComplexGeometry.Torus.Lift
public import ComplexGeometry.Torus.TranslationProjection

/-!
# Recognizing a compact torus from local lattice lifts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace X] [ChartedSpace E X]
  {J : Type*} {U : X → Opens X}

theorem map_lattice_span_mem (e : D ≃L[ℂ] E) (b : Basis J ℝ D)
    {v : D} (h : v ∈ Submodule.span ℤ (range b)) :
    e v ∈ Submodule.span ℤ (range (b.map (e.toLinearEquiv.restrictScalars ℝ))) := by
  let L := Submodule.span ℤ (range (b.map (e.toLinearEquiv.restrictScalars ℝ)))
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact Submodule.subset_span ⟨j,rfl⟩
  | zero => exact (map_zero e).symm ▸ L.zero_mem
  | add x y _ _ ihx ihy => rw [map_add]; exact L.add_mem ihx ihy
  | smul c x _ ih => rw [map_zsmul]; exact L.smul_mem c ih

variable [FiniteDimensional ℂ E] [ConnectedSpace X] [T2Space X] [CompactSpace X]

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

/-- The local lifts give a local biholomorphism to a fixed torus, whose
period lattice can differ from that of the covering torus. -/
theorem isComplexTorus_of_lattice_lifts [Finite J] (e : D ≃L[ℂ] E)
    (b : Basis J ℝ D) (g : X → X → D) (hU : ∀ i, i ∈ U i)
    (hg : ∀ i, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ (g i) i)
    (hl : ∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ Submodule.span ℤ (range b)) :
    IsComplexTorus E X := by
  let L := Submodule.span ℤ (range (b.map (e.toLinearEquiv.restrictScalars ℝ)))
  let p := fun x ↦ translationProjection L (e (g x x))
  refine (isComplexTorus_translationQuotient L).of_compact_localDiffeomorph (π := p) ?_
  intro i
  have he := (hg i).comp 𝓘(ℂ,E) E (e.toDiffeomorph.isLocalDiffeomorph (g i i))
  apply localDiffeomorphAt_congr
    (he.comp _ _ (isLocalDiffeomorph_translationProjection L _))
  filter_upwards [(U i).isOpen.eventually_mem (hU i)] with x hx
  apply (translationProjection_eq_iff L).mpr
  change e (g i x) - e (g x x) ∈ L
  rw [← map_sub]
  exact map_lattice_span_mem e b (hl x i x (hU x) hx)

end ComplexGeometry
