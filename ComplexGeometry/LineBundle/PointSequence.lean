module

public import ComplexGeometry.LineBundle.PointFibre
public import ComplexGeometry.LineBundle.PointKernel
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Oka.LocalImage

/-!
# The short exact sequence for subtracting one point

For a section cutting out a simple point, contraction gives the kernel
of the sheaf map to the fibre. No compactness or connectedness is used.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  {s : L.sections} {b : B}

variable (h : IsPointSection s b) (K : LineCocycle ℂ B κ)
include h

theorem IsPointSection.contractSection_comp_pointEvaluation :
    (contractSection s K).moduleMap ≫ K.pointEvaluation b = 0 := by
  ext U t
  change (K.pointEvaluation b).val.app U ((contractSection s K).mapOn (unop U) t) = 0
  apply (K.pointEvaluation_eq_zero_iff b _).2
  exact (h.mem_range_contractSection_iff _).1 ⟨t, rfl⟩

/-- The sequence of `Hom(L,K)`, `K` and the skyscraper of the fibre at `b`. -/
def IsPointSection.pointSequence (h : IsPointSection s b) (K : LineCocycle ℂ B κ) :
    ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)) :=
  ShortComplex.mk _ _ (h.contractSection_comp_pointEvaluation K)

theorem IsPointSection.shortExact_pointSequence : (h.pointSequence K).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (h.mono_contractSection K) (K.epi_pointEvaluation b)
  apply (Oka.Transfer.exact_iff _).2
  intro U t ht x hx
  change (K.pointEvaluation b).val.app (op U) t = 0 at ht
  obtain ⟨a, ha⟩ := (h.mem_range_contractSection_iff t).2
    ((K.pointEvaluation_eq_zero_iff b t).1 ht)
  refine ⟨U, le_rfl, hx, a, ?_⟩
  change (contractSection s K).mapOn U a = _
  simpa only [Oka.Transfer.rst_id] using ha

end ComplexGeometry.LineCocycle
