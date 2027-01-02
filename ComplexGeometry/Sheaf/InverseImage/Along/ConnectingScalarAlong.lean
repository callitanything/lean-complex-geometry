module

public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarNaturality
public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarVanish
public import ComplexGeometry.Sheaf.InverseImage.Along.ClassAlong
public import ComplexGeometry.Sheaf.InverseImage.Along.LocalScalarAlong
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Sheaf.Cohomology.Connecting.ConnectingComparison

/-!
# Vanishing after the connecting homomorphism on a fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.Limits
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

variable {X : Type} [TopologicalSpace X]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {Z : TopCat.{0}} (i : Z ⟶ TopCat.of X)
  {D : Opens X} (h : ⊤ ≤ BaseMap.pre i D) (r : Coeff R D)
  {T : ShortComplex (SheafOfModules.{0} R)} (hT : T.ShortExact)
  {G : AbSheaf Z} (a : under T.X₁ ⟶ (BaseMap.push i).obj G)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

set_option backward.isDefEq.respectTransparency false

theorem alongConnecting_smul (x : Sec T.X₃ D) :
    alongConnecting i (under_exact hT) h (r • x) =
      Sheaf.H.map (localScalarAlong i h r T.X₁) 1
        (alongConnecting i (under_exact hT) h x) := by
  let : PreservesFiniteLimits (BaseMap.inv i) := BaseMap.left i
  let : PreservesFiniteColimits (BaseMap.inv i) := BaseMap.right i
  let : (BaseMap.inv i).Additive := BaseMap.additive i
  let : (BaseMap.inv i).PreservesZeroMorphisms := inferInstance
  let S := (T.map (SheafOfModules.toSheaf R)).map (BaseMap.inv i)
  let hS : S.ShortExact := (under_exact hT).map_of_exact (BaseMap.inv i)
  let u : S ⟶ S := {
    τ₁ := localScalarAlong i h r T.X₁
    τ₂ := localScalarAlong i h r T.X₂
    τ₃ := localScalarAlong i h r T.X₃
    comm₁₂ := (localScalarAlong_natural i h r T.f).symm
    comm₂₃ := (localScalarAlong_natural i h r T.g).symm }
  change connectingS hS 0 ((BaseMap.atTop S.X₃).symm (along i (under T.X₃) h (r • x))) =
    Sheaf.H.map (localScalarAlong i h r T.X₁) 1
      (connectingS hS 0 ((BaseMap.atTop S.X₃).symm (along i (under T.X₃) h x)))
  rw [← localScalarAlong_along i h r T.X₃ x]
  have hn := Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens Z)) u.τ₃
    (along i (under T.X₃) h x)
  change Sheaf.H.map u.τ₃ 0 ((BaseMap.atTop S.X₃).symm (along i (under T.X₃) h x)) =
    (BaseMap.atTop S.X₃).symm ((localScalarAlong i h r T.X₃).hom.app (op ⊤)
      (along i (under T.X₃) h x)) at hn
  rw [← hn]
  exact Sheaf.H.δ_naturality 0 1 rfl hS hS u _

/-- A scalar annihilating the first term after restriction also
annihilates the image of the boundary. -/
theorem classAlong_smul_eq_zero
    (ha : ∀ (V : Opens X) (e : V ≤ D) (s : Sec T.X₁ V),
      BaseMap.sec i a V (ρ R e r • s) = 0) (x : Sec T.X₃ D) :
    classAlong i (under_exact hT) a h (r • x) = 0 := by
  change Sheaf.H.map (BaseMap.adjoint i a) 1
    (alongConnecting i (under_exact hT) h (r • x)) = 0
  rw [alongConnecting_smul i h r hT x, ← Sheaf.H.map_comp_apply,
    localScalarAlong_comp_zero i h r T.X₁ a ha]
  simp [Sheaf.H.map_apply]

end DirectImage

end ComplexGeometry
