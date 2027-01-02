module

public import ComplexGeometry.Surface.OneForm.Primitive.Vanishing
public import ComplexGeometry.Surface.OneForm.Divisor.EulerBound
public import ComplexGeometry.Surface.Intersection.Pairing.Torsion
public import ComplexGeometry.Surface.Classification.PositiveDimension
public import ComplexGeometry.Surface.MinimalModel.GeneralType
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.OneForm.Primitive.LinearCombination
public import ComplexGeometry.Surface.OneForm.Wedge
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Divisor.Positive.Powers
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Intersection.Twisted.ChangePair
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere

/-!
# Strict positivity from a form with a zero and a nonzero exterior product
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open LineCocycle
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ι κ : Type*}
  {d : finrank ℂ E = 2} {K : LineCocycle E X κ} {L : LineCocycle E X ι}

open scoped ENat TauCeti.ComplexManifold
open holomorphicOneForms

/-- A locally exact form with an actual zero and a nonzero exterior
product forces positive topological Euler number on a minimal surface
of general type. The zero may lie on a divisorial component. -/
theorem positive_of_wedge (hm : IsMinimalSurface E X) (hg : IsSurfaceOfGeneralType E X)
    (b : Basis (Fin 2) ℂ E) {α β : holomorphicOneForms E X}
    (hp : HasLocalPrimitives α) (hz : ∃ x, α.val x = 0) (hw : wedge b α β ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  obtain ⟨J,D,s,hs,hzD,⟨f,hf⟩,hl,he⟩ := exists_divisor_euler_bound hm.dimension b hw
  by_contra! hn
  have hne : f ≠ 0 := by
    intro h
    apply hw
    rw [← hf,h]
    apply Subtype.ext
    funext x
    simp [Hom.mapSections_apply]
  have hD : ∃ x, s.val x = 0 := by
    by_contra! h
    have ht : D.IsTorsion := ⟨1,by decide,isTrivial_power ⟨s,h⟩ 1⟩
    have heq := he (by
      rw [ht.intersectionNumber_right_eq_zero, ht.intersectionNumber_right_eq_zero] at hl ⊢
      omega)
    obtain ⟨x,hx⟩ := hz
    exact h x ((heq x).mp hx)
  have hk := hm.canonical_isNefOnCurves
    (show kodairaDimension E X ≠ ⊥ by rw [hg.2]; norm_num)
  have ha := hg.algebraicDimension_eq_two
  have hsplit := nefOnCurves_and_pos_of_split_nonpos ha (hk.power 1)
    (by simpa only [Nat.cast_one, power_one, canonicalSquare] using
      hm.canonicalSquare_pos_of_kodairaDimension_two hg.2) hs hne hD
    (by rw [Nat.cast_one,power_one]; omega)
  have hzα := vanishing_of_positive ha hsplit.1 hsplit.2 hs hD hp hzD
  apply hw
  rw [hzα,wedge_eq_zero_iff]
  simp

end ComplexGeometry.SurfaceIndex
