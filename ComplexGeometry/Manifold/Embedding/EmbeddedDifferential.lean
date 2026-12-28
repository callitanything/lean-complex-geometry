module

public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas
public import ComplexGeometry.Manifold.Canonical.Ring.Order
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Derivative.LocalInverse

/-!
# Differential of the inclusion and independence of the atlas

The identity map between the two complex structures is biholomorphic.
The order comparison uses a common model for the two atlases.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F E M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

variable {S : Set M}

namespace EmbeddedAtlas

variable (A : EmbeddedAtlas F E S) [IsManifold 𝓘(ℂ, E) ∞ M]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem injective_mfderiv_val (x : S) :
    letI := A.chartedSpace
    Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (Subtype.val : S → M) x) := by
  let := A.chartedSpace
  let := A.isManifold
  have hg := ((A.chart x).regular _ (A.mem_source x)).contMDiffAt
    ((A.chart x).open_source.mem_nhds (A.mem_source x))
  have hi := A.contMDiff_val.contMDiffAt (x := x)
  have hc := mfderiv_comp x (hg.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hchart : Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (chartAt F x) x) :=
    ((isLocalDiffeomorphAt_chartAt (mem_chart_source F x)).mfderivToContinuousLinearEquiv (by simp)).injective
  change Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (Subtype.val : S → M) x)
  change Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) ((A.chart x).toFun ∘ Subtype.val) x) at hchart
  rw [hc] at hchart
  intro u v huv
  apply hchart
  change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) (A.chart x).toFun x.val)
      ((mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (Subtype.val : S → M) x) u) =
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) (A.chart x).toFun x.val)
      ((mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (Subtype.val : S → M) x) v)
  rw [huv]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The identity on points between the charts of any two embedded atlases. -/
def equiv (C : EmbeddedAtlas G E S) :
    @Diffeomorph ℂ _ F _ _ G _ _ F _ G _ 𝓘(ℂ, F) 𝓘(ℂ, G)
      ↥S _ A.chartedSpace ↥S _ C.chartedSpace ∞ := by
  refine @Diffeomorph.mk ℂ _ F _ _ G _ _ F _ G _ 𝓘(ℂ, F) 𝓘(ℂ, G)
    S _ A.chartedSpace S _ C.chartedSpace ∞ (Equiv.refl S) ?_ ?_
  · let := A.chartedSpace
    exact C.contMDiff_iff.mpr A.contMDiff_val
  · let := C.chartedSpace
    exact A.contMDiff_iff.mpr C.contMDiff_val

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
@[simp]
theorem equiv_apply (C : EmbeddedAtlas G E S) (x : S) : A.equiv C x = x := by
  rfl

/-- Canonical order in a specified embedded atlas. -/
def order : ℕ :=
  @canonicalOrder F ↥S _ _ _ A.chartedSpace A.isManifold

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem order_eq [FiniteDimensional ℂ F] (C : EmbeddedAtlas F E S) :
    A.order = C.order := by
  apply Nat.dvd_antisymm
  · exact @canonicalOrder_dvd_of_localDiffeomorph S S _ _ F _ _ A.chartedSpace C.chartedSpace
      id A.isManifold C.isManifold _ (@Diffeomorph.isLocalDiffeomorph ℂ _ F _ _ F _ _ F _ F _ 𝓘(ℂ, F) 𝓘(ℂ, F)
        S _ A.chartedSpace S _ C.chartedSpace ∞ (A.equiv C))
  · exact @canonicalOrder_dvd_of_localDiffeomorph S S _ _ F _ _ C.chartedSpace A.chartedSpace
      id C.isManifold A.isManifold _ (@Diffeomorph.isLocalDiffeomorph ℂ _ F _ _ F _ _ F _ F _ 𝓘(ℂ, F) 𝓘(ℂ, F)
        S _ C.chartedSpace S _ A.chartedSpace ∞ (C.equiv A))

end EmbeddedAtlas

end ComplexGeometry
