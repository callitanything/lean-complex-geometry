module

public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Differential.Bracket
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.DefiningSection.Transport
import ComplexGeometry.LineBundle.Section.Jacobian.CriticalBracket
import ComplexGeometry.LineBundle.Section.Jacobian.RatioDifferential
import ComplexGeometry.Manifold.Product.SumDifferential
import ComplexGeometry.Surface.Anticanonical.SectionCoordinates

/-!
# The square and cubic ratios give coordinates at a critical point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections} {x : M}
variable {v : (H.power 3).sections}
variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))

variable (hx : s.val x ≠ 0) (hz : sectionBracket s t x = 0)

include hu hp hn ha hv he hx hz in
theorem injective_square_cubic_critical :
    Injective ((modelDifferential E ℂ (fun y ↦ u.val y / s.val y ^ 2 - u.val x / s.val x ^ 2) x).prod
      (modelDifferential E ℂ (fun y ↦ v.val y / s.val y ^ 3) x)) := by
  have hh : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ u.val y / s.val y ^ 2) x :=
    (H.power 2).contMDiffAt_div u (H.powSection s 2) (pow_ne_zero 2 hx)
  rw [modelDifferential_sub_const hh]
  have hR := weightedJacobian_zero_of_bracket s t k u (Or.inl hx) hz
  have hv₀ : v.val x = 0 := by rw [he,i.sectionsEquiv_zero_iff]; exact hR
  have hd : sectionDifferential v x =
      i.hom.val x • sectionDifferential (weightedJacobian k s t u) x := by
    rw [he,i.sectionDifferential_at_zero hR]
  have hd' := sectionDifferential_power_ratio_frame s v hx
  rw [hv₀,mul_zero,zero_smul,add_zero,hd] at hd'
  have hₐ : a ∈ commonZeros s t := ha.symm ▸ mem_singleton _
  have h := (weightedJacobian_parameters hu hp hₐ hn hv k hx hR).2.2
    ((sectionBracket_zero_iff s t hx).mp hz)
  intro b c hbc
  apply h
  have h₁ := congrArg Prod.fst hbc
  refine Prod.ext h₁ ?_
  have hn' : modelDifferential E ℂ (fun y ↦ v.val y / s.val y ^ 3) x b =
      modelDifferential E ℂ (fun y ↦ v.val y / s.val y ^ 3) x c := congrArg Prod.snd hbc
  apply mul_left_cancel₀ (i.ne_zero x)
  exact (DFunLike.congr_fun hd' b).trans ((congrArg (fun r ↦ s.val x ^ 3 * r) hn').trans
    (DFunLike.congr_fun hd' c).symm)

end ComplexGeometry.LineCocycle
