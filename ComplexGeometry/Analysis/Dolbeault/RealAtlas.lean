module

public import ANNS.ChapterIII.PairedOrientation
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Euclidean real coordinates for a pure complex atlas -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Classical ContDiff Manifold Topology

namespace ComplexGeometry.DolbeaultRealAtlas

variable {n : ℕ}

abbrev RealModel (n : ℕ) := EuclideanSpace ℝ (Fin (n * 2))

/-- Forget the Euclidean norm without changing the order of coordinates. -/
def toPaired (n : ℕ) : RealModel n ≃L[ℝ] Atlas.Paired.Model n :=
  EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (n * 2))

/-- The interleaved Euclidean real coordinates mapped to complex coordinates. -/
def toComplex (n : ℕ) : RealModel n ≃L[ℝ] H n :=
  (toPaired n).trans (Atlas.Paired.join n)

/-- A coordinate axis in the interleaved Euclidean model. -/
def axis (n : ℕ) (i : Fin (n * 2)) : RealModel n :=
  (toPaired n).symm (Pi.single i 1)

theorem toComplex_axis_real (i : Fin n) :
    toComplex n (axis n (Atlas.Paired.index i 0)) = OneOne.e i := by
  simpa [toComplex, axis] using Atlas.Paired.join_real i

theorem toComplex_axis_imag (i : Fin n) :
    toComplex n (axis n (Atlas.Paired.index i 1)) = Complex.I • OneOne.e i := by
  simpa [toComplex, axis] using Atlas.Paired.join_imag i

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
  (b : A.Pure n)

/-- Distinguished charts in the Euclidean real model. -/
def coord (x : X) : OpenPartialHomeomorph X (RealModel n) :=
  (Atlas.Paired.coord b x).trans (toPaired n).symm.toHomeomorph.toOpenPartialHomeomorph

theorem source (x : X) : (coord b x).source = (b.coord x).source := by
  ext z
  simp [coord, Atlas.Paired.source]

theorem target (x : X) : (coord b x).target = toComplex n ⁻¹' (b.coord x).target := by
  ext z
  simp [coord, toComplex, Atlas.Paired.target]

theorem mem (x : X) : x ∈ (coord b x).source := by
  rw [source]
  exact b.mem x

theorem trans_mem (x y : X) {z : RealModel n}
    (hz : z ∈ ((coord b x).symm.trans (coord b y)).source) :
    toPaired n z ∈ ((Atlas.Paired.coord b x).symm.trans (Atlas.Paired.coord b y)).source :=
  ⟨hz.1.2, hz.2.1⟩

theorem transition (x y : X) :
    ⇑((coord b x).symm.trans (coord b y)) =
      (toPaired n).symm ∘ ((Atlas.Paired.coord b x).symm.trans (Atlas.Paired.coord b y)) ∘ toPaired n := rfl

/-- The charted space is supplied explicitly and is not a global instance. -/
@[instance_reducible] def charted : ChartedSpace (RealModel n) X where
  atlas := Set.range (coord b)
  chartAt := coord b
  mem_chart_source := mem b
  chart_mem_atlas := fun x ↦ Set.mem_range_self x

theorem chartAt_eq (x : X) :
    letI := charted b
    chartAt (RealModel n) x = coord b x := rfl

/-- The transported transitions are real smooth in every dimension. -/
theorem smooth (r : ℕ∞ω) :
    letI := charted b
    IsManifold 𝓘(ℝ,RealModel n) r X := by
  let := charted b
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  have hm := Atlas.Paired.trans_mem b x y (trans_mem b x y hz.1)
  have ha := (Atlas.Pure.transition (b.admitted x) (b.admitted y)).forward _ hm
  have hb := (ha.contDiffAt (n := r)).restrict_scalars ℝ
  have ht : ⇑((coord b x).symm.trans (coord b y)) =
      (toComplex n).symm ∘ ((b.coord x).symm.trans (b.coord y)) ∘ toComplex n := rfl
  rw [ht]
  exact ((toComplex n).symm.contDiff.contDiffAt.comp z
    (hb.comp z (toComplex n).contDiff.contDiffAt)).contDiffWithinAt

/-- The interleaved Euclidean charts have positive transition determinants. -/
theorem positive (x y : X) {z : RealModel n}
    (hz : z ∈ ((coord b x).symm.trans (coord b y)).source) :
    0 < LinearMap.det (fderiv ℝ ((coord b x).symm.trans (coord b y)) z).toLinearMap := by
  have hp := Atlas.Paired.positive b x y (trans_mem b x y hz)
  have hm := Atlas.Paired.trans_mem b x y (trans_mem b x y hz)
  have ha := (Atlas.Pure.transition (b.admitted x) (b.admitted y)).forward _ hm
  have hf := ((ha.contDiffAt (n := ∞)).restrict_scalars ℝ).differentiableAt (by simp)
  have hp' : DifferentiableAt ℝ ((Atlas.Paired.coord b x).symm.trans (Atlas.Paired.coord b y)) (toPaired n z) := by
    rw [Atlas.Paired.transition]
    exact (Atlas.Paired.join n).symm.differentiableAt.comp _
      (hf.comp _ (Atlas.Paired.join n).differentiableAt)
  have hc := (toPaired n).symm.hasFDerivAt.comp z (hp'.hasFDerivAt.comp z (toPaired n).hasFDerivAt)
  rw [transition, hc.fderiv]
  exact hp.trans_eq (LinearMap.det_conj
    (fderiv ℝ ((Atlas.Paired.coord b x).symm.trans (Atlas.Paired.coord b y)) (toPaired n z)).toLinearMap
    (toPaired n).symm.toLinearEquiv).symm

end ComplexGeometry.DolbeaultRealAtlas
