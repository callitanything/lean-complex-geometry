module

public import ComplexGeometry.AnalyticSet.Equation.PieceEquations
public import ComplexGeometry.AnalyticSet.Component.RegularComponent

/-!
# Connected components of the regular part of a hypersurface

Different components can meet in their closures only at singular points.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

variable {T : Set M}

/-- A connected component of the regular locus, before taking its closure. -/
def regularComponents (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (Z : Set M) : Set (Set M) :=
  connectedComponentIn (hypersurfaceRegularLocus E Z) '' hypersurfaceRegularLocus E Z

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem connected_of_mem_regularComponents (ht : T ∈ regularComponents E Z) :
    IsConnected T := by
  obtain ⟨y, hy, rfl⟩ := ht
  exact isConnected_connectedComponentIn_iff.mpr hy

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem closure_eq_hypersurfacePiece (ht : T ∈ regularComponents E Z) :
    closure T = hypersurfacePiece E Z (connectedComponentIn (hypersurfaceRegularLocus E Z)) T := by
  obtain ⟨y, hy, rfl⟩ := ht
  unfold hypersurfacePiece
  congr 1
  ext z
  constructor
  · intro hz
    exact ⟨connectedComponentIn_subset _ _ hz, (connectedComponentIn_eq hz).symm⟩
  · rintro ⟨hz, he⟩
    rw [← he]
    exact mem_connectedComponentIn hz

theorem inter_regularLocus_eq (ht : T ∈ regularComponents E Z) :
    closure T ∩ hypersurfaceRegularLocus E Z = T := by
  obtain ⟨a, ha, rfl⟩ := ht
  apply Set.Subset.antisymm
  · rintro y ⟨hyc, hyR⟩
    have hfreq := mem_closure_iff_frequently.mp hyc
    have hloc := eventually_mem_regular_component hyR
    obtain ⟨z, hz, hze⟩ := (hfreq.and_eventually hloc).exists
    have hzR := connectedComponentIn_subset _ _ hz
    have hcomp : connectedComponentIn (hypersurfaceRegularLocus E Z) a =
        connectedComponentIn (hypersurfaceRegularLocus E Z) y :=
      (connectedComponentIn_eq hz).trans (hze hzR)
    rw [hcomp]
    exact mem_connectedComponentIn hyR
  · intro y hy
    exact ⟨subset_closure hy, connectedComponentIn_subset _ _ hy⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem regularComponents_eq_of_mem {U : Set M}
    (ht : T ∈ regularComponents E Z) (hu : U ∈ regularComponents E Z)
    (hx : x ∈ T) (hy : x ∈ U) : T = U := by
  obtain ⟨a, ha, rfl⟩ := ht
  obtain ⟨b, hb, rfl⟩ := hu
  exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm

theorem regularComponents_eq_of_closure_subset {U : Set M}
    (ht : T ∈ regularComponents E Z) (hu : U ∈ regularComponents E Z)
    (hs : closure T ⊆ closure U) : T = U := by
  obtain ⟨x, hx⟩ := (connected_of_mem_regularComponents ht).nonempty
  have hxR : x ∈ hypersurfaceRegularLocus E Z := by
    obtain ⟨a, ha, rfl⟩ := ht
    exact connectedComponentIn_subset _ _ hx
  have hxU : x ∈ U := by
    rw [← inter_regularLocus_eq hu]
    exact ⟨hs (subset_closure hx), hxR⟩
  exact regularComponents_eq_of_mem ht hu hx hxU

end ComplexGeometry
