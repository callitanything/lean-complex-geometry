module

public import ComplexGeometry.Surface.Ruled.Numerical.FibreVanishing
public import ComplexGeometry.Sheaf.DirectImage.Vanishing.ZeroImage
public import ComplexGeometry.Surface.Fibration.DirectImage.SurfaceLineImage

/-!
# Direct images on a ruling in fibre degrees at least minus one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsHolomorphicFibreBundle

open Module LineCocycle CurveDivisor CategoryTheory.Limits

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

theorem isZero_image_of_sphere_degree
    (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} (L : LineCocycle E X ι) (q : ℕ)
    (hd : -1 ≤ ((line (point b)).pullback h.1).intersectionNumber d L)
    (h₀ : q = 0 → ((line (point b)).pullback h.1).intersectionNumber d L < 0) :
    IsZero (higherDirectImage h.1 L.moduleSheaf q) := by
  apply isZero_of_subsingleton_moduleStalk
  intro c
  obtain ⟨z,hz⟩ := exists_ne c
  obtain ⟨x,rfl⟩ := h.2.1 z
  exact subsingleton_imageStalk_of_subsingleton_fibreLine h.1 c L
    (dense_fibreDivisorSection h.1 c ⟨x,hz⟩) h.1.continuous.isProperMap q
    (h.subsingleton_sphere_fibre_line d b L q hd h₀ c)

theorem subsingleton_cohomology_of_sphere_degree_neg_one
    (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} (L : LineCocycle E X ι)
    (hd : ((line (point b)).pullback h.1).intersectionNumber d L = -1) (q : ℕ) :
    Subsingleton (L.cohomology q) :=
  subsingleton_moduleCohomology_of_zero_images h.1 (fun n ↦
    h.isZero_image_of_sphere_degree d b L n hd.ge (fun _ ↦ by rw [hd]; decide)) q

/-- The positive-degree higher direct images all vanish already in fibre
degree minus one. -/
def sphereDirectImageEquiv
    (h : IsHolomorphicFibreBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} (L : LineCocycle E X ι)
    (hd : -1 ≤ ((line (point b)).pullback h.1).intersectionNumber d L) (q : ℕ) :
    L.cohomology q ≃ₗ[ℂ] moduleCohomology ((holomorphicPushforward h.1).obj L.moduleSheaf) q :=
  acyclicDirectImageEquiv h.1 L.moduleSheaf (fun n ↦
    h.isZero_image_of_sphere_degree d b L (n+1) hd (by simp)) q

end ComplexGeometry.IsHolomorphicFibreBundle
