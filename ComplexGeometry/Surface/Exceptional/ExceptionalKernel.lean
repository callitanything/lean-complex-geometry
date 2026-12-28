module

public import ComplexGeometry.Surface.Contraction.Descent.Homology
public import ComplexGeometry.Surface.Contraction.Exceptional
public import ComplexGeometry.Curve.Degree.CurveChernPeriod

/-!
# The exceptional class generates the integral kernel in degree two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

open CategoryTheory Limits AlgebraicTopology

universe u v w

namespace Contraction

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ} (D : Contraction e i)

open TauCeti

abbrev exceptionalClass : IntegralHomology X 2 := curveClass D.curve.holomorphic

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [SecondCountableTopology X]

theorem ker_map_two :
    LinearMap.ker (IntegralHomology.map D.projection 2) =
      Submodule.span ℤ {D.exceptionalClass} := by
  let j : C(RiemannSphere,X) := ⟨i,D.curve.holomorphic.continuous⟩
  let c : IntegralHomology RiemannSphere 2 := complexFundamentalClass RiemannSphere
  rw [D.ker_map 1]
  change LinearMap.range (IntegralHomology.map j 2) =
    Submodule.span ℤ {IntegralHomology.map j 2 (-c)}
  apply Submodule.ext
  intro u
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨d,hd⟩ := (complexHomologicalOrientation RiemannSphere).exists_eq_zsmul_fundamentalClass
      Complex.finrank_real_complex x
    rw [← complexFundamentalClass_def] at hd
    have hx : x = d • c := hd
    refine ⟨-d,?_⟩
    simp only [hx,map_neg,neg_smul,smul_neg,neg_neg,map_zsmul]
    exact int_smul_eq_zsmul (inferInstance : Module ℤ (IntegralHomology X 2)) _ _
  · rintro ⟨d,rfl⟩
    refine ⟨d • (-c),?_⟩
    rw [map_zsmul]
    exact (int_smul_eq_zsmul (inferInstance : Module ℤ (IntegralHomology X 2)) _ _).symm

@[simp] theorem map_exceptionalClass :
    IntegralHomology.map D.projection 2 D.exceptionalClass = 0 :=
  LinearMap.mem_ker.mp (by rw [D.ker_map_two]; exact Submodule.mem_span_singleton_self _)

theorem map_two_eq_zero_iff {x : IntegralHomology X 2} :
    IntegralHomology.map D.projection 2 x = 0 ↔ ∃ k : ℤ, k • D.exceptionalClass = x := by
  rw [← LinearMap.mem_ker,D.ker_map_two,Submodule.mem_span_singleton]
  exact exists_congr fun k ↦ iff_of_eq (congrArg (· = x)
    (int_smul_eq_zsmul (inferInstance : Module ℤ (IntegralHomology X 2)) k D.exceptionalClass))

end Contraction

end ComplexGeometry
