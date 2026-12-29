module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The four-vector identity on a free abelian group of rank three
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

private theorem on_integral_basis {f g : (Fin 3 → ℤ) → ℚ}
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (he : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) (x : Fin 3 → ℤ) : f x = g x := by
  let F := (AddMonoidHom.mk' f hf).toIntLinearMap
  let G := (AddMonoidHom.mk' g hg).toIntLinearMap
  have e : F = G := by
    apply (Pi.basisFun ℤ (Fin 3)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact he i
  exact LinearMap.congr_fun e x

/-- The alternating product vanishes because four basis vectors in
rank three have a repetition. Only additivity over the integers is used. -/
theorem alternating_minor_integral_three
    (B : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℚ)
    (h : ∀ x y z, B x (y + z) = B x y + B x z) (hs : ∀ x y, B x y = - B y x)
    (i j : Fin 3) (v w : Fin 3 → ℤ) :
    let e : Fin 3 → Fin 3 → ℤ := fun k ↦ Pi.single k 1
    B (e i) v * B (e j) w - B (e i) w * B (e j) v = B (e i) (e j) * B v w := by
  let e : Fin 3 → Fin 3 → ℤ := fun k ↦ Pi.single k 1
  have h' (x y z) : B (x + y) z = B x z + B y z := by
    rw [hs (x + y),h,hs z x,hs z y,neg_add,neg_neg,neg_neg]
  have hd (x) : B x x = 0 := by
    linarith only [hs x x]
  refine on_integral_basis (f := fun x ↦ B (e i) x * B (e j) w - B (e i) w * B (e j) x)
    (g := fun x ↦ B (e i) (e j) * B x w) (by intros; simp only [h]; ring)
    (by intros; rw [h',mul_add]) ?_ v
  intro k
  refine on_integral_basis (f := fun y ↦ B (e i) (e k) * B (e j) y - B (e i) y * B (e j) (e k))
    (g := fun y ↦ B (e i) (e j) * B (e k) y) (by intros; simp only [h]; ring)
    (by intros; rw [h,mul_add]) ?_ w
  intro l
  change B (e i) (e k) * B (e j) (e l) - B (e i) (e l) * B (e j) (e k) =
    B (e i) (e j) * B (e k) (e l)
  rcases (show i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hd]; ring
  · rw [hd,hs (e j) (e i)]; ring
  · rw [hd,hs (e j) (e i),hs (e k) (e i)]; ring
  · rw [hd]; ring
  · rw [hd,hs (e k) (e j)]; ring
  · rw [hd]; ring

end ComplexGeometry
