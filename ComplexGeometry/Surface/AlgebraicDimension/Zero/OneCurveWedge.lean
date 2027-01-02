module
public import ComplexGeometry.LineBundle.Canonical.DifferentialWedge
public import ComplexGeometry.Manifold.Product.SumDifferential
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveLocalPair
public import ComplexGeometry.LineBundle.Canonical.CanonicalOpenEquiv
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodInverse
import ComplexGeometry.Manifold.Product.ProductDifferential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.LineBundle.Section.Power.FlatJacobian

/-! # The differential wedge of Čech coordinates -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open Module
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (k : Basis (Fin 2) ℂ E)

/-- A polynomial shear in the second coordinate does not change the wedge. -/
theorem planeWedge_shear {f g : X → ℂ} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) (a : ℂ) (n : ℕ) :
    planeWedge k (modelDifferential E ℂ f x)
        (modelDifferential E ℂ (fun y ↦ g y + a * f y ^ n) x) =
      planeWedge k (modelDifferential E ℂ f x) (modelDifferential E ℂ g x) := by
  have hd : ∃ b : ℂ, ∀ v : E,
      modelDifferential E ℂ (fun y ↦ f y ^ n) x v = b * modelDifferential E ℂ f x v := by
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      intro v
      change modelDifferential E ℂ (fun _ : X ↦ (1 : ℂ)) x v = _
      simp only [modelDifferential, mfderiv_const, zero_mul]
      rfl
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨f x ^ n + f x * b, ?_⟩
      intro v
      have he : (fun y ↦ f y ^ (n + 1)) = (fun y ↦ f y ^ n) * f := by
        funext y
        exact pow_succ (f y) n
      rw [he, modelDifferential_mul (hf.pow n) hf, hb]
      ring
  obtain ⟨b, hb⟩ := hd
  have hc (v : E) : modelDifferential E ℂ (fun _ : X ↦ a) x v = 0 := by
    change (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (fun _ : X ↦ a) x) v = 0
    rw [mfderiv_const]
    rfl
  have hh (v : E) : modelDifferential E ℂ (fun y ↦ g y + a * f y ^ n) x v =
      modelDifferential E ℂ g x v + a * b * modelDifferential E ℂ f x v := by
    change modelDifferential E ℂ (g + ((fun _ : X ↦ a) * (fun y ↦ f y ^ n))) x v = _
    rw [modelDifferential_add hg (contMDiffAt_const.mul (hf.pow n)),
      modelDifferential_mul contMDiffAt_const (hf.pow n), hc, mul_zero, add_zero, hb]
    ring
  simp only [planeWedge, hh]
  ring
end ComplexGeometry

namespace ComplexGeometry.LineCocycle.IntegralFlatFrames
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {ι : Type*}
  {F : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames F U z m) (k : Basis (Fin 2) ℂ E) (s : F.sections)
  (n : ℕ) (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)

/-- The local differential wedge in the canonical and power frames. -/
def primitiveLocalWedge (i : X) :
    ((canonicalLine E X).tensor (F.power (n + 1))).sectionsOn (D.cover i) := by
  let u : HolomorphicFunction E (D.cover i) := ⟨D.coefficient s i,D.coefficient_contMDiff s i⟩
  let v : HolomorphicFunction E (D.cover i) := ⟨D.primitiveCoefficient n c i,D.primitiveCoefficient_contMDiff n c i⟩
  let w : (canonicalLine E X).sectionsOn (D.cover i) :=
    (canonicalOpenEquiv E (D.cover i)).symm (differentialWedge k u v)
  have hframe : (fun x : D.cover i ↦ (D.frame i).val x ^ (n + 1)) ∈
      (F.power (n + 1)).sectionsOn (D.cover i) := by
    change _ ∈ ((F.power (n + 1)).pullback (contMDiff_subtypeVal (U := D.cover i))).sections
    rw [pullback_power]
    exact ((F.restrict (D.cover i)).powSection (D.frame i) (n + 1)).property
  let h : (F.power (n + 1)).sectionsOn (D.cover i) := ⟨_,hframe⟩
  refine ⟨fun x ↦ w.val x * h.val x, ?_⟩
  change _ ∈ (((canonicalLine E X).tensor (F.power (n + 1))).pullback
    (contMDiff_subtypeVal (U := D.cover i))).sections
  rw [pullback_tensor]
  exact (((canonicalLine E X).restrict (D.cover i)).tensorSections
    ((F.power (n + 1)).restrict (D.cover i)) w h).property

/-- The local wedge is the ordinary Jacobian times the frame power. -/
theorem primitiveLocalWedge_apply (i : X) (x : D.cover i) :
    (D.primitiveLocalWedge k s n c i).val x =
      planeWedge k (modelDifferential E ℂ (D.coefficient s i) x)
        (modelDifferential E ℂ (D.primitiveCoefficient n c i) x) *
        (D.frame i).val x ^ (n + 1) := by rfl

set_option backward.isDefEq.respectTransparency false in
/-- The local wedges agree across overlaps, including the Čech shear term. -/
theorem primitiveLocalWedge_compatible
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z) (i j : X) :
    ((canonicalLine E X).tensor (F.power (n + 1))).restrictSections inf_le_left
        (D.primitiveLocalWedge k s n c i) =
      ((canonicalLine E X).tensor (F.power (n + 1))).restrictSections inf_le_right
        (D.primitiveLocalWedge k s n c j) := by
  let R : Opens X := D.cover i ⊓ D.cover j
  let li : R → D.cover i := Opens.inclusion inf_le_left
  let lj : R → D.cover j := Opens.inclusion inf_le_right
  let fi : HolomorphicFunction E (D.cover i) := ⟨D.coefficient s i,D.coefficient_contMDiff s i⟩
  let fj : HolomorphicFunction E (D.cover j) := ⟨D.coefficient s j,D.coefficient_contMDiff s j⟩
  let gi : HolomorphicFunction E (D.cover i) := ⟨D.primitiveCoefficient n c i,D.primitiveCoefficient_contMDiff n c i⟩
  let gj : HolomorphicFunction E (D.cover j) := ⟨D.primitiveCoefficient n c j,D.primitiveCoefficient_contMDiff n c j⟩
  apply Subtype.ext
  funext x
  change (D.primitiveLocalWedge k s n c i).val (li x) =
    (D.primitiveLocalWedge k s n c j).val (lj x)
  rw [primitiveLocalWedge_apply,primitiveLocalWedge_apply]
  let a := frameTransition F D.frame i j x
  let b : ℂ := (refinedIntegralTransition U D.cover D.refines z i j x : ℂ)
  have he₁ : (fj ∘ lj) =ᶠ[𝓝 x] (fun y ↦ a * (fi ∘ li) y) := by
    filter_upwards [(D.locally_constant i j).eventually_eq x] with y hy
    change D.coefficient s j (lj y) = a * D.coefficient s i (li y)
    rw [D.coefficient_change s i j y,hy]
  have he₂ : (gj ∘ lj) =ᶠ[𝓝 x] (fun y ↦ a ^ n * ((gi ∘ li) y + b * (fi ∘ li) y ^ n)) := by
    filter_upwards [(D.locally_constant i j).eventually_eq x,
      (refinedIntegralTransition U D.cover D.refines z i j).isLocallyConstant.eventually_eq x] with y hy hz
    change D.primitiveCoefficient n c j (lj y) = _
    rw [D.primitiveCoefficient_change s n c hc i j y,hy]
    have hz' : (refinedIntegralTransition U D.cover D.refines z i j y : ℂ) = b :=
      congrArg (fun t : ℤ ↦ (t : ℂ)) hz
    rw [hz']
    rfl
  have hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fi ∘ li) x :=
    (fi.contMDiff (li x)).comp x (contMDiff_inclusion inf_le_left x)
  have hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (gi ∘ li) x :=
    (gi.contMDiff (li x)).comp x (contMDiff_inclusion inf_le_left x)
  have hw := planeWedge_of_eventually_eq_const_mul k hf (hg.add (contMDiffAt_const.mul (hf.pow n)))
    a (a ^ n) he₁ he₂
  change planeWedge k (modelDifferential E ℂ (fj ∘ lj) x) (modelDifferential E ℂ (gj ∘ lj) x) =
    (a * a ^ n) * planeWedge k (modelDifferential E ℂ (fi ∘ li) x)
      (modelDifferential E ℂ (fun y ↦ (gi ∘ li) y + b * (fi ∘ li) y ^ n) x) at hw
  rw [planeWedge_shear k hf hg b n] at hw
  rw [modelDifferential_inclusion_comp inf_le_right fj x,
    modelDifferential_inclusion_comp inf_le_right gj x,
    modelDifferential_inclusion_comp inf_le_left fi x,
    modelDifferential_inclusion_comp inf_le_left gi x] at hw
  change planeWedge k (modelDifferential E ℂ (D.coefficient s j) (lj x))
      (modelDifferential E ℂ (D.primitiveCoefficient n c j) (lj x)) = _ at hw
  rw [hw]
  dsimp [a]
  rw [frameTransition_apply]
  have hj := D.frame_ne_zero j (lj x)
  change planeWedge k (modelDifferential E ℂ fi (li x)) (modelDifferential E ℂ gi (li x)) *
      (D.frame i).val (li x) ^ (n + 1) =
    (((D.frame i).val (li x) / (D.frame j).val (lj x)) *
      ((D.frame i).val (li x) / (D.frame j).val (lj x)) ^ n *
      planeWedge k (modelDifferential E ℂ fi (li x)) (modelDifferential E ℂ gi (li x))) *
      (D.frame j).val (lj x) ^ (n + 1)
  rw [pow_succ,div_pow]
  field_simp
  ring

/-- The local Čech wedges glue to a canonical section with the frame power. -/
def primitiveGlobalWedge
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z) :
    ((canonicalLine E X).tensor (F.power (n + 1))).sections := ⟨
  fun x ↦ (D.primitiveLocalWedge k s n c x).val ⟨x,D.mem x⟩, by
    apply ((canonicalLine E X).tensor (F.power (n + 1))).mem_sections_of_locally
    intro x
    refine ⟨D.cover x,D.mem x,?_⟩
    have he : (fun y : D.cover x ↦ (D.primitiveLocalWedge k s n c y.val).val ⟨y.val,D.mem y.val⟩) =
        (D.primitiveLocalWedge k s n c x).val := by
      funext y
      have h := D.primitiveLocalWedge_compatible k s n c hc x y.val
      exact (congrFun (congrArg Subtype.val h) ⟨y.val,y.property,D.mem y.val⟩).symm
    change (fun y : D.cover x ↦ (D.primitiveLocalWedge k s n c y.val).val ⟨y.val,D.mem y.val⟩) ∈ _
    rw [he]
    exact (D.primitiveLocalWedge k s n c x).property⟩

/-- The global wedge agrees with the local expression in each frame. -/
theorem primitiveGlobalWedge_apply
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z) (i : X) (x : D.cover i) :
    (D.primitiveGlobalWedge k s n c hc).val x.val =
      (D.primitiveLocalWedge k s n c i).val x := by
  change (D.primitiveLocalWedge k s n c x.val).val ⟨x.val,D.mem x.val⟩ = _
  have h := D.primitiveLocalWedge_compatible k s n c hc i x.val
  exact (congrFun (congrArg Subtype.val h) ⟨x.val,x.property,D.mem x.val⟩).symm

/-- A nonzero wedge makes the pair of Čech coordinates a local biholomorphism. -/
theorem primitiveCoordinates_isLocalDiffeomorphAt
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z) (i : X) (x : D.cover i)
    (h : (D.primitiveGlobalWedge k s n c hc).val x.val ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) ∞
      (fun y : D.cover i ↦ ![D.coefficient s i y,D.primitiveCoefficient n c i y]) x := by
  have hw : planeWedge k (modelDifferential E ℂ (D.coefficient s i) x)
      (modelDifferential E ℂ (D.primitiveCoefficient n c i) x) ≠ 0 := by
    intro hz
    apply h
    rw [D.primitiveGlobalWedge_apply k s n c hc i x, primitiveLocalWedge_apply,hz,zero_mul]
  apply isLocalDiffeomorphAt_of_planeWedge k
  · filter_upwards [] with y j
    fin_cases j
    · exact D.coefficient_contMDiff s i y
    · exact D.primitiveCoefficient_contMDiff n c i y
  · exact hw

end ComplexGeometry.LineCocycle.IntegralFlatFrames
