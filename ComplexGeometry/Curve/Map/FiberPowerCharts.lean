module

public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Fibration.Connected.CodiscreteFibers
public import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm

/-!
# Disjoint charts above one value of a finite map of curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}

/-- All charts use the same centered base parameter. Their domains may
be shrunk separately before taking a common neighborhood downstairs. -/
structure FiberPowerCharts (q : D → B) (b : B) where
  chart : ↥(q ⁻¹' {b}) → OpenPartialHomeomorph D ℂ
  compatible : ∀ i, chart i ∈ maximalAtlas 𝓘(ℂ) 1 D
  mem : ∀ i, i.val ∈ (chart i).source
  center : ∀ i, chart i i.val = 0
  separate : Pairwise fun i j ↦ Disjoint (chart i).source (chart j).source
  pos : ∀ i : ↥(q ⁻¹' {b}), 0 < localMultiplicity q i.val
  base : ∀ i, ∀ x ∈ (chart i).source, q x ∈ (chartAt ℂ b).source
  power : ∀ i, ∀ x ∈ (chart i).source, curveParameter b (q x) =
    chart i x ^ localMultiplicity q i.val

omit [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ) ∞ D] in
theorem not_eventuallyConst_of_finite_fiber [T1Space D] (x : D)
    (hf : (q ⁻¹' {q x}).Finite) : ¬ EventuallyConst q (𝓝 x) := by
  intro h
  let : Nonempty B := ⟨q x⟩
  obtain ⟨z,hz⟩ := eventuallyConst_iff_exists_eventuallyEq.mp h
  have hm : ∀ᶠ y in 𝓝 x, q y = q x := hz.trans (Eventually.of_forall fun _ ↦ hz.eq_of_nhds.symm)
  let _ := nhdsNE_neBot_curve x
  have ho : ((q ⁻¹' {q x}) \ {x})ᶜ ∈ 𝓝 x :=
    (hf.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨y,hy,hy',hne⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and
    ((eventually_mem_set.mpr ho).filter_mono nhdsWithin_le_nhds |>.and
      (show ∀ᶠ y in 𝓝[≠] x, y ≠ x from self_mem_nhdsWithin))).exists
  exact hy' ⟨hy,hne⟩

theorem exists_fiberPowerCharts [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q)
    (hf : (q ⁻¹' {b}).Finite) (U : ↥(q ⁻¹' {b}) → Set D) (hU : ∀ i, U i ∈ 𝓝 i.val) :
    ∃ A : FiberPowerCharts q b, ∀ i, (A.chart i).source ⊆ U i := by
  obtain ⟨V,hV,hdis⟩ := hf.t2_separation
  have hm (x : D) : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q y :=
    Eventually.of_forall fun y ↦ (hq y).mdifferentiableAt (by simp)
  have hn (i : ↥(q ⁻¹' {b})) : ¬ EventuallyConst q (𝓝 i.val) :=
    not_eventuallyConst_of_finite_fiber _ (by rwa [show q i.val = b from i.property])
  have hb (i : ↥(q ⁻¹' {b})) : q i.val ∈ (chartAt ℂ b).source := by
    rw [show q i.val = b from i.property]
    exact mem_chart_source _ _
  choose c hc hx hc0 hsub hpow using fun i : ↥(q ⁻¹' {b}) ↦
    exists_chart_eq_pow_localMultiplicity (hm i.val) (hn i) (chart_mem_maximalAtlas b) (hb i)
      (inter_mem (hU i) ((hV i.val).2.mem_nhds (hV i.val).1))
  refine ⟨⟨c, hc, hx, hc0, ?_, fun i ↦ (localMultiplicity_pos_iff (hm _)).mpr (hn i),
    fun i x hy ↦ (hpow i x hy).1, ?_⟩, fun i ↦ (hsub i).trans inter_subset_left⟩
  · intro i j hij
    exact (hdis i.property j.property (fun he ↦ hij (Subtype.ext he))).mono
      ((hsub i).trans inter_subset_right) ((hsub j).trans inter_subset_right)
  · intro i x hy
    simpa only [curveParameter, show q i.val = b from i.property] using (hpow i x hy).2

def fiberPowerCharts [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q)
    (hf : (q ⁻¹' {b}).Finite) : FiberPowerCharts q b :=
  (exists_fiberPowerCharts hq hf (fun _ ↦ univ) (fun _ ↦ univ_mem)).choose

end ComplexGeometry
