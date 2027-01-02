module

import ComplexGeometry.Surface.Residue.Evaluation.TubeComponents
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatioUnique
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Divisor.Factorization.OpenPresentation
import ComplexGeometry.LineBundle.Section.Identity

/-!
# The coefficient of the primitive fiber and the direct image ratio
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)

open CurveDivisor

namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]
  (hr : IsClosedMap p) (h : (p ⁻¹' {b}).Nonempty)

include hr h

theorem hasProportionalFiberAt_of_factor {n : ℕ} {f : (D.primitiveLine.power n).Hom L}
    (he : f.mapSections (D.primitiveLine.powSection D.primitiveSection n) = s)
    (hf : ∀ x, p x = b → f.val x ≠ 0) :
    HasProportionalFiberAt hp s b ((n : ℚ) / D.multiplicity) := by
  have hz : IsClosed {x | f.val x = 0} := isClosed_equal f 0
  let W : Opens B := ⟨(p '' {x | f.val x = 0})ᶜ,(hr _ hz).isOpen_compl⟩
  let U := W ⊓ CurveDivisor.domain (point b) b
  have hb : b ∈ U := by
    refine ⟨?_,CurveDivisor.mem_domain _ b⟩
    rintro ⟨x,hx,hb⟩
    exact hf x hb hx
  have hU : U ≤ CurveDivisor.domain (point b) b := inf_le_right
  have hchart : (U : Set B) ⊆ (chartAt ℂ b).source := fun _ hz ↦ (hU hz).1
  obtain ⟨t,_,ht⟩ := exists_singleParameter_on hb hchart
  have hf' : ∀ x ∈ fiberTube hp.continuous U, f.val x ≠ 0 :=
    fun x hx hh ↦ hx.1 ⟨x,hh,rfl⟩
  obtain ⟨x,hx⟩ := h
  have hzero := (fiberDivisorSection_zero_iff hp b x).mpr hx
  obtain ⟨j,_⟩ := D.exists_component hzero
  have hne : Nonempty ↥(divisorComponents (fiberDivisorSection hp b)) := ⟨j⟩
  have hm : (D.multiplicity : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (D.multiplicity_pos ⟨x,hzero⟩).ne'
  have hu := (D.presents_primitive_pow n).map_on_open f hf'
  rw [he] at hu
  refine Or.inr ⟨U,hb,hchart,t,ht,_,inferInstance,hne,fun _ ↦ X,_,_,_,_,
    D.presents_parameter hp b hU ht,hu,D.tube_hasTransverseArcs hp b hb,D.weight_pos,?_⟩
  intro i
  rw [← D.multiplicity_mul_primitiveWeight i,Nat.cast_mul,Nat.cast_mul,← mul_assoc,
    div_mul_cancel₀ _ hm]

theorem ratio_eq_of_factor (ho : IsOpenMap p) (hs : Surjective p)
    {n : ℕ} {f : (D.primitiveLine.power n).Hom L}
    (he : f.mapSections (D.primitiveLine.powSection D.primitiveSection n) = s)
    (hf : ∀ x, p x = b → f.val x ≠ 0) {q : ℚ} (hq : HasFiberRatioAt hp s b q) :
    q = (n : ℚ) / D.multiplicity :=
  hq.unique (D.hasProportionalFiberAt_of_factor hp b hr h he hf).hasFiberRatioAt ho hr hs

end LineCocycle.IsCompactDivisor

end ComplexGeometry
