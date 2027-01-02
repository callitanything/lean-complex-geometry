module

import ComplexGeometry.Sheaf.Constant.Restriction.ConstantChangeInjection
import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantFiber

/-!
# Torsion in degree one for constant coefficients
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

/-- Torsion can be tested on the coefficients, on an arbitrary space. -/
theorem injective_nsmul_constant_one (X : TopCat.{0}) {P : Type} [AddCommGroup P]
    (n : ℕ) (hn : Function.Injective (fun p : P ↦ n • p)) :
    Function.Injective (fun x : Hs (GX X P) 1 ↦ n • x) := by
  let k : P →ₗ[ℤ] P := n • LinearMap.id
  have hk : Function.Injective k := hn
  have he : coefficient X k = n • (𝟙 (GX X P)) := by
    ext U s
    rfl
  have hm (x : Hs (GX X P) 1) : Sheaf.H.map (coefficient X k) 1 x = n • x := by
    rw [he]
    have hmap := (Sheaf.functorH _ 1).map_nsmul
      (f := 𝟙 (GX X P)) (n := n)
    have hval := ConcreteCategory.congr_hom hmap x
    change Sheaf.H.map (n • (𝟙 (GX X P))) 1 x = n • Sheaf.H.map (𝟙 (GX X P)) 1 x at hval
    simpa using hval
  intro x y hxy
  apply injective_constant_coefficient_one k hk X
  simpa only [hm] using hxy

namespace DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
  (p : C(X, B)) (hp : IsProperMap p)

attribute [local instance] push_leftExact push_additive enough has_ext

include hp in
theorem injective_nsmul_integral_stalk (b : B) {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun x : (constantPresheaf p ℤ).stalk b ↦ n • x) := by
  let J := injectiveResolution (GX (TopCat.of X) ℤ)
  let e := properFiberEquiv p J hp b
  intro x y hxy
  apply e.injective
  have hinj : Function.Injective (fun a : ℤ ↦ n • a) := by
    intro a c hac
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    apply mul_left_cancel₀ hn'
    simpa only [nsmul_eq_mul] using hac
  apply injective_nsmul_constant_one (TopCat.of (p ⁻¹' {b})) n hinj
  simpa only [map_nsmul] using congrArg e hxy

end DirectImage

end ComplexGeometry
