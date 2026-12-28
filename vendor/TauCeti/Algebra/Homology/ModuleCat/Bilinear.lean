/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/ModuleCat/Bilinear.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Products on the cohomology of cochain complexes of modules

Let `K₁`, `K₂` and `K₀` be `ℕ`-indexed cochain complexes of modules over a commutative ring `R`,
and let `μ p q n h : K₁ᵖ → K₂^q → K₀ⁿ`, for `h : p + q = n`, be a family of bilinear maps obeying
the **Leibniz rule**

`d (μ a b) = μ (d a) b + (-1) ^ p μ a (d b)`  for `a` of degree `p`.

Such families are the products of cochains: cup products of singular, Čech or Hochschild cochains,
and the multiplication of a differential graded algebra. The Leibniz rule makes the product of two
cocycles a cocycle (`TauCeti.CochainComplex.moduleCatCyclesMap₂`), and the product of a coboundary
and a cocycle, in either order, a coboundary. So the product descends to an `R`-bilinear map
`Hᵖ(K₁) × H^q(K₂) → Hⁿ(K₀)` on cohomology (`TauCeti.CochainComplex.moduleCatHomologyMap₂`),
computed on classes of cocycles by the product of representatives
(`TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ`). Associativity, units and graded
commutativity of products of cochains pass to the products on cohomology, and cochain maps which
intertwine two such products intertwine the products on cohomology
(`TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂`), as do cochain maps intertwining them
up to coboundaries on cocycles, as provided by a cochain homotopy
(`TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range`). Associativity up
to coboundaries on cocycles, as provided by an associativity homotopy, is enough for associativity
on cohomology (`TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc_of_sub_mem_range`).

Connecting maps of short exact sequences are derivations of compatible products
(`TauCeti.CochainComplex.δ_moduleCatHomologyMap₂`). If a product of the middle terms of three
short exact sequences `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` induces a product of the quotients, and its
products with elements of the kernels lie in the kernel, then

`δ (x y) = (δ x) y + (-1)ᵖ x (δ y)`  for `x` of degree `p`.

Two cases of this are the Leibniz rule for the Bockstein homomorphism of a sequence of
coefficients, and the Leibniz rule for the differential `d₁` of the spectral sequence of a
multiplicatively filtered complex `K`, which is the connecting map of the sequence
`0 ⟶ F^(s+1) K / F^(s+2) K ⟶ F^s K / F^(s+2) K ⟶ F^s K / F^(s+1) K ⟶ 0`.

## Main definitions

* `TauCeti.CochainComplex.moduleCatCyclesMap₂`: the product of cocycles.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂`: the product on cohomology.

## Main results

* `TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂`: the product of cocycles is the product of
  the underlying cochains.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ`: the product of the classes of two
  cocycles is the class of their product.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ_moduleCatCyclesMk`: the same for cocycles
  given as elements of the cochain modules.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_left`,
  `TauCeti.CochainComplex.moduleCatHomologyMap₂_unit_right`: the class of a `0`-cocycle which is a
  unit for the product of cochains is a unit for the product on cohomology.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc`: associativity of products of cochains gives
  associativity of the products on cohomology.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_assoc_of_sub_mem_range`: so does associativity up
  to coboundaries on cocycles.
* `TauCeti.CochainComplex.moduleCatHomologyMap₂_comm`: two products of cochains related by
  `μ' b a = c • μ a b` induce products on cohomology related in the same way.
* `TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂`: naturality under cochain maps
  intertwining the products.
* `TauCeti.CochainComplex.homologyMap_moduleCatHomologyMap₂_of_sub_mem_range`: so does naturality
  up to coboundaries on cocycles.
* `TauCeti.CochainComplex.δ_moduleCatHomologyMap₂`: the connecting map of a short exact sequence
  is a derivation of compatible products.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, Lemma 3.6 (the coboundary of a cup product).
* A. Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, the multiplicative structure
  of the cohomological Serre spectral sequence after Theorem 1.14, whose differentials are
  derivations.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v

namespace TauCeti.CochainComplex

variable {R : Type u} [CommRing R] {K₁ K₂ K₀ : CochainComplex (ModuleCat.{v} R) ℕ}
  (μ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₀.X n)
  (hμ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₀.d n (n + 1)).hom (μ p q n h a b) =
      μ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))

include hμ in
/-- The product of two cocycles is a cocycle. -/
private lemma d_apply_μ_iCycles {p q n : ℕ} (h : p + q = n) (a : K₁.cycles p) (b : K₂.cycles q) :
    (K₀.d n (n + 1)).hom (μ p q n h ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b)) = 0 := by
  rw [hμ]
  simp

/-- **The product of cocycles**: for a family of products obeying the Leibniz rule, the product of
the underlying cochains of two cocycles, as a cocycle. -/
def moduleCatCyclesMap₂ (p q n : ℕ) (h : p + q = n) :
    K₁.cycles p →ₗ[R] K₂.cycles q →ₗ[R] K₀.cycles n :=
  LinearMap.mk₂ R
    (fun a b ↦ K₀.moduleCatCyclesMk (μ p q n h ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b))
      (n + 1) (by simp) (d_apply_μ_iCycles μ hμ h a b))
    (fun a a' b ↦ K₀.moduleCat_iCycles_injective n (by simp))
    (fun r a b ↦ K₀.moduleCat_iCycles_injective n (by simp))
    (fun a b b' ↦ K₀.moduleCat_iCycles_injective n (by simp))
    (fun r a b ↦ K₀.moduleCat_iCycles_injective n (by simp))

/-- On underlying cochains, the product of cocycles is the product of cochains. -/
@[simp]
theorem iCycles_moduleCatCyclesMap₂ (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p)
    (b : K₂.cycles q) :
    (K₀.iCycles n).hom (moduleCatCyclesMap₂ μ hμ p q n h a b) =
      μ p q n h ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b) := by
  simp [moduleCatCyclesMap₂]

include hμ in
/-- A coboundary times a cocycle has zero class. -/
private lemma homologyπ_moduleCatCyclesMap₂_toCycles_left {p q n : ℕ} (h : p + q = n) (i : ℕ)
    (y : K₁.X i) (b : K₂.cycles q) :
    (K₀.homologyπ n).hom (moduleCatCyclesMap₂ μ hμ p q n h ((K₁.toCycles i p).hom y) b) = 0 := by
  by_cases hip : (ComplexShape.up ℕ).Rel i p
  · obtain rfl : i + 1 = p := hip
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨i + q, by omega⟩
    -- by the Leibniz rule, `d y ⌣ b = d (y ⌣ b)`
    have key : moduleCatCyclesMap₂ μ hμ (i + 1) q (m + 1) h ((K₁.toCycles i (i + 1)).hom y) b =
        (K₀.toCycles m (m + 1)).hom (μ i q m (by omega) y ((K₂.iCycles q).hom b)) := by
      apply K₀.moduleCat_iCycles_injective
      have hd := hμ i q m (by omega) y ((K₂.iCycles q).hom b)
      simp only [moduleCat_d_iCycles_apply, map_zero, smul_zero, add_zero] at hd
      simp [hd]
    rw [key]
    exact (K₀.moduleCat_homologyπ_eq_zero_iff (m := m) (by simp) _).2 ⟨_, rfl⟩
  · rw [K₁.toCycles_eq_zero hip]
    simp

include hμ in
/-- A cocycle times a coboundary has zero class. -/
private lemma homologyπ_moduleCatCyclesMap₂_toCycles_right {p q n : ℕ} (h : p + q = n)
    (a : K₁.cycles p) (i : ℕ) (y : K₂.X i) :
    (K₀.homologyπ n).hom (moduleCatCyclesMap₂ μ hμ p q n h a ((K₂.toCycles i q).hom y)) = 0 := by
  by_cases hiq : (ComplexShape.up ℕ).Rel i q
  · obtain rfl : i + 1 = q := hiq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + i, by omega⟩
    -- by the Leibniz rule, `a ⌣ d y = (-1) ^ p d (a ⌣ y)`
    have key : moduleCatCyclesMap₂ μ hμ p (i + 1) (m + 1) h a ((K₂.toCycles i (i + 1)).hom y) =
        (-1 : ℤ) ^ p •
          (K₀.toCycles m (m + 1)).hom (μ p i m (by omega) ((K₁.iCycles p).hom a) y) := by
      apply K₀.moduleCat_iCycles_injective
      have hd := hμ p i m (by omega) ((K₁.iCycles p).hom a) y
      simp only [moduleCat_d_iCycles_apply, map_zero, LinearMap.zero_apply, zero_add] at hd
      simp [hd, smul_smul, ← mul_pow]
    rw [key, map_zsmul, (K₀.moduleCat_homologyπ_eq_zero_iff (m := m) (by simp) _).2 ⟨_, rfl⟩,
      smul_zero]
  · rw [K₂.toCycles_eq_zero hiq]
    simp

/-- The product with a fixed cocycle on the left, on cohomology. -/
private def moduleCatHomologyMap₂Left (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p) :
    K₂.homology q ⟶ K₀.homology n :=
  (CokernelCofork.IsColimit.desc' (K₂.homologyIsCokernel _ q rfl)
    (ModuleCat.ofHom (moduleCatCyclesMap₂ μ hμ p q n h a) ≫ K₀.homologyπ n) (by
      ext y
      exact homologyπ_moduleCatCyclesMap₂_toCycles_right μ hμ h a _ y)).val

private lemma moduleCatHomologyMap₂Left_homologyπ (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p)
    (b : K₂.cycles q) :
    (moduleCatHomologyMap₂Left μ hμ p q n h a).hom ((K₂.homologyπ q).hom b) =
      (K₀.homologyπ n).hom (moduleCatCyclesMap₂ μ hμ p q n h a b) :=
  ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc' (K₂.homologyIsCokernel _ q rfl)
    (ModuleCat.ofHom (moduleCatCyclesMap₂ μ hμ p q n h a) ≫ K₀.homologyπ n) _).property b

/-- The product on the left with a cocycle, on cohomology, as a linear function of the cocycle. -/
private def moduleCatHomologyMap₂Cycles (p q n : ℕ) (h : p + q = n) :
    K₁.cycles p ⟶ ModuleCat.of R (K₂.homology q →ₗ[R] K₀.homology n) :=
  ModuleCat.ofHom (X := K₁.cycles p)
    { toFun a := (moduleCatHomologyMap₂Left μ hμ p q n h a).hom
      map_add' a a' := LinearMap.ext fun β ↦ by
        obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
        simp only [moduleCatHomologyMap₂Left_homologyπ, map_add, LinearMap.add_apply]
      map_smul' r a := LinearMap.ext fun β ↦ by
        obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
        simp only [moduleCatHomologyMap₂Left_homologyπ, LinearMap.smul_apply, RingHom.id_apply]
        rw [map_smul, LinearMap.smul_apply, map_smul] }

private lemma toCycles_comp_moduleCatHomologyMap₂Cycles (p q n : ℕ) (h : p + q = n) :
    K₁.toCycles ((ComplexShape.up ℕ).prev p) p ≫ moduleCatHomologyMap₂Cycles μ hμ p q n h = 0 := by
  ext y : 2
  refine LinearMap.ext fun β ↦ ?_
  obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
  exact (moduleCatHomologyMap₂Left_homologyπ μ hμ p q n h _ b).trans
    (homologyπ_moduleCatCyclesMap₂_toCycles_left μ hμ h _ y b)

/-- **The product on cohomology** `Hᵖ(K₁) × H^q(K₂) → Hⁿ(K₀)`, `p + q = n`, of a family of products
of cochains obeying the Leibniz rule: the class of the product of representing cocycles
(`TauCeti.CochainComplex.moduleCatHomologyMap₂_homologyπ`). -/
def moduleCatHomologyMap₂ (p q n : ℕ) (h : p + q = n) :
    K₁.homology p →ₗ[R] K₂.homology q →ₗ[R] K₀.homology n :=
  (CokernelCofork.IsColimit.desc' (K₁.homologyIsCokernel _ p rfl)
    (moduleCatHomologyMap₂Cycles μ hμ p q n h)
    (toCycles_comp_moduleCatHomologyMap₂Cycles μ hμ p q n h)).val.hom

/-- **The product on classes**: the product of the classes of two cocycles is the class of their
product. -/
@[simp]
theorem moduleCatHomologyMap₂_homologyπ (p q n : ℕ) (h : p + q = n) (a : K₁.cycles p)
    (b : K₂.cycles q) :
    moduleCatHomologyMap₂ μ hμ p q n h ((K₁.homologyπ p).hom a) ((K₂.homologyπ q).hom b) =
      (K₀.homologyπ n).hom (moduleCatCyclesMap₂ μ hμ p q n h a b) := by
  have hfac := ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc'
    (K₁.homologyIsCokernel _ p rfl) (moduleCatHomologyMap₂Cycles μ hμ p q n h)
    (toCycles_comp_moduleCatHomologyMap₂Cycles μ hμ p q n h)).property a
  rw [moduleCatHomologyMap₂, ← moduleCatHomologyMap₂Left_homologyπ]
  exact LinearMap.congr_fun hfac _

section Unit

variable
  (ε : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₂.X n)
  (hε : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₂.d n (n + 1)).hom (ε p q n h a b) =
      ε (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ε p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))

end Unit

section Unit

variable
  (ε : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₁.X n)
  (hε : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₁.d n (n + 1)).hom (ε p q n h a b) =
      ε (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ε p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))

end Unit

section Assoc

variable {K₃ K₁₂ K₂₃ : CochainComplex (ModuleCat.{v} R) ℕ}
  (μ₁₂ : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂.X q →ₗ[R] K₁₂.X n)
  (hμ₁₂ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
    (K₁₂.d n (n + 1)).hom (μ₁₂ p q n h a b) =
      μ₁₂ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₂ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂.d q (q + 1)).hom b))
  (μ₂₃ : ∀ p q n : ℕ, p + q = n → K₂.X p →ₗ[R] K₃.X q →ₗ[R] K₂₃.X n)
  (hμ₂₃ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₂.X p) (b : K₃.X q),
    (K₂₃.d n (n + 1)).hom (μ₂₃ p q n h a b) =
      μ₂₃ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₂.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₂₃ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₃.d q (q + 1)).hom b))
  (μ₁₂₃ : ∀ p q n : ℕ, p + q = n → K₁₂.X p →ₗ[R] K₃.X q →ₗ[R] K₀.X n)
  (hμ₁₂₃ : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁₂.X p) (b : K₃.X q),
    (K₀.d n (n + 1)).hom (μ₁₂₃ p q n h a b) =
      μ₁₂₃ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁₂.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₂₃ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₃.d q (q + 1)).hom b))
  (μ₁₂₃' : ∀ p q n : ℕ, p + q = n → K₁.X p →ₗ[R] K₂₃.X q →ₗ[R] K₀.X n)
  (hμ₁₂₃' : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂₃.X q),
    (K₀.d n (n + 1)).hom (μ₁₂₃' p q n h a b) =
      μ₁₂₃' (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₂₃' p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((K₂₃.d q (q + 1)).hom b))

end Assoc

section Comm

variable
  (μ' : ∀ p q n : ℕ, p + q = n → K₂.X p →ₗ[R] K₁.X q →ₗ[R] K₀.X n)
  (hμ' : ∀ (p q n : ℕ) (h : p + q = n) (b : K₂.X p) (a : K₁.X q),
    (K₀.d n (n + 1)).hom (μ' p q n h b a) =
      μ' (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((K₂.d p (p + 1)).hom b) a +
        (-1 : ℤ) ^ p • μ' p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) b
          ((K₁.d q (q + 1)).hom a))

end Comm

section Naturality

variable {L₁ L₂ L₀ : CochainComplex (ModuleCat.{v} R) ℕ}
  (ν : ∀ p q n : ℕ, p + q = n → L₁.X p →ₗ[R] L₂.X q →ₗ[R] L₀.X n)
  (hν : ∀ (p q n : ℕ) (h : p + q = n) (a : L₁.X p) (b : L₂.X q),
    (L₀.d n (n + 1)).hom (ν p q n h a b) =
      ν (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((L₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • ν p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((L₂.d q (q + 1)).hom b))
  (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (f₀ : K₀ ⟶ L₀)

/-- **Naturality of the product on cohomology, up to coboundaries.** Cochain maps `f₁`, `f₂` and
`f₀` such that, for all cocycles `a` and `b`, the difference `f₀ (μ a b) - ν (f₁ a) (f₂ b)` is a
coboundary `d x` intertwine the induced products on cohomology. This is the case when the two
composites are related by a cochain homotopy `K` of degree `-1`, with
`f₀ (μ a b) - ν (f₁ a) (f₂ b) = d K(a, b) ± K(d a, b) ± K(a, d b)`. The coboundary may be taken from
any degree `k`; the differential `d k n` vanishes unless `k + 1 = n`. -/
theorem homologyMap_moduleCatHomologyMap₂_of_sub_mem_range {p q n : ℕ} (k : ℕ) (h : p + q = n)
    (hf : ∀ (a : K₁.X p) (b : K₂.X q), (K₁.d p (p + 1)).hom a = 0 → (K₂.d q (q + 1)).hom b = 0 →
      (f₀.f n).hom (μ p q n h a b) - ν p q n h ((f₁.f p).hom a) ((f₂.f q).hom b) ∈
        LinearMap.range (L₀.d k n).hom)
    (α : K₁.homology p) (β : K₂.homology q) :
    (homologyMap f₀ n).hom (moduleCatHomologyMap₂ μ hμ p q n h α β) =
      moduleCatHomologyMap₂ ν hν p q n h ((homologyMap f₁ p).hom α) ((homologyMap f₂ q).hom β) := by
  obtain ⟨a, rfl⟩ := K₁.moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := K₂.moduleCat_homologyπ_surjective q β
  obtain ⟨x, hx⟩ := hf ((K₁.iCycles p).hom a) ((K₂.iCycles q).hom b) (by simp) (by simp)
  simp only [moduleCat_homologyMap_homologyπ, moduleCatHomologyMap₂_homologyπ]
  exact L₀.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d x (by simp [hx])

/-- **Naturality of the product on cohomology.** Cochain maps `f₁`, `f₂` and `f₀` such that
`f₀ (μ a b) = ν (f₁ a) (f₂ b)` on cochains intertwine the induced products on cohomology. -/
theorem homologyMap_moduleCatHomologyMap₂
    (hf : ∀ (p q n : ℕ) (h : p + q = n) (a : K₁.X p) (b : K₂.X q),
      (f₀.f n).hom (μ p q n h a b) = ν p q n h ((f₁.f p).hom a) ((f₂.f q).hom b))
    (p q n : ℕ) (h : p + q = n) (α : K₁.homology p) (β : K₂.homology q) :
    (homologyMap f₀ n).hom (moduleCatHomologyMap₂ μ hμ p q n h α β) =
      moduleCatHomologyMap₂ ν hν p q n h ((homologyMap f₁ p).hom α) ((homologyMap f₂ q).hom β) :=
  homologyMap_moduleCatHomologyMap₂_of_sub_mem_range μ hμ ν hν f₁ f₂ f₀ n h
    (fun a b _ _ ↦ by simp [hf]) α β

end Naturality

section Connecting

variable {S₁ S₂ S₀ : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ)}
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (hS₀ : S₀.ShortExact)
  (μ₂₂ : ∀ p q n : ℕ, p + q = n → S₁.X₂.X p →ₗ[R] S₂.X₂.X q →ₗ[R] S₀.X₂.X n)
  (hμ₂₂ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₂.X p) (b : S₂.X₂.X q),
    (S₀.X₂.d n (n + 1)).hom (μ₂₂ p q n h a b) =
      μ₂₂ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((S₁.X₂.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₂₂ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((S₂.X₂.d q (q + 1)).hom b))
  (μ₃₃ : ∀ p q n : ℕ, p + q = n → S₁.X₃.X p →ₗ[R] S₂.X₃.X q →ₗ[R] S₀.X₃.X n)
  (hμ₃₃ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₃.X p) (b : S₂.X₃.X q),
    (S₀.X₃.d n (n + 1)).hom (μ₃₃ p q n h a b) =
      μ₃₃ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((S₁.X₃.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₃₃ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((S₂.X₃.d q (q + 1)).hom b))
  (μ₁₃ : ∀ p q n : ℕ, p + q = n → S₁.X₁.X p →ₗ[R] S₂.X₃.X q →ₗ[R] S₀.X₁.X n)
  (hμ₁₃ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₁.X p) (b : S₂.X₃.X q),
    (S₀.X₁.d n (n + 1)).hom (μ₁₃ p q n h a b) =
      μ₁₃ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((S₁.X₁.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₁₃ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((S₂.X₃.d q (q + 1)).hom b))
  (μ₃₁ : ∀ p q n : ℕ, p + q = n → S₁.X₃.X p →ₗ[R] S₂.X₁.X q →ₗ[R] S₀.X₁.X n)
  (hμ₃₁ : ∀ (p q n : ℕ) (h : p + q = n) (a : S₁.X₃.X p) (b : S₂.X₁.X q),
    (S₀.X₁.d n (n + 1)).hom (μ₃₁ p q n h a b) =
      μ₃₁ (p + 1) q (n + 1) ((Nat.succ_add p q).trans (congrArg Nat.succ h))
          ((S₁.X₃.d p (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • μ₃₁ p (q + 1) (n + 1) ((Nat.add_succ p q).trans (congrArg Nat.succ h)) a
          ((S₂.X₁.d q (q + 1)).hom b))

end Connecting

end TauCeti.CochainComplex
