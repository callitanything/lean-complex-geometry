module

public import ComplexGeometry.Sheaf.Cohomology.Connecting.Iterate
public import ComplexGeometry.Sheaf.Cohomology.Cup.Basic

/-!
# The cup product and iterated connecting maps

Let `A ⊗ Z i → Z' i` be maps of families of short exact sequences. If the product of
a class `x` of degree `q` with a section `y` is the image of a section `z` under `q`
connecting maps, then the product of `x` with the image of `y` under `l` connecting
maps is `(-1)^(ql)` times the image of `z` under `q + l` connecting maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

open HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)} [IsTensorExact A]
  {Z Y Z' Y' : ℕ → SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {f : ∀ i, Z i ⟶ Y i} {g : ∀ i, Y i ⟶ Z (i + 1)} {w : ∀ i, f i ≫ g i = 0}
  {f' : ∀ i, Z' i ⟶ Y' i} {g' : ∀ i, Y' i ⟶ Z' (i + 1)} {w' : ∀ i, f' i ≫ g' i = 0}

/-- Let `z` be a class of degree zero of `Z' k` whose image under `q` connecting maps
is the image of `x ∪ y` in the cohomology of `Z' j`. Then the image of the product of
`x` with the image of `y` under `l` connecting maps is `(-1)^(ql)` times the image of
`z` under `q + l` connecting maps. -/
theorem moduleCup_iterate_right (hS : ∀ i, (ShortComplex.mk (f i) (g i) (w i)).ShortExact)
    (hT : ∀ i, (ShortComplex.mk (f' i) (g' i) (w' i)).ShortExact)
    (a : ∀ i, moduleTensor A (Z i) ⟶ Z' i) (b : ∀ i, moduleTensor A (Y i) ⟶ Y' i)
    (h₁ : ∀ i, a i ≫ f' i = moduleTensorMap (𝟙 A) (f i) ≫ b i)
    (h₂ : ∀ i, b i ≫ g' i = moduleTensorMap (𝟙 A) (g i) ≫ a (i + 1))
    {q : ℕ} (x : moduleCohomology A q) (l : ℕ) :
    ∀ (i j k : ℕ) (h : i + l = j) (hk : j + q = k) (y : moduleCohomology (Z j) 0)
      (z : moduleCohomology (Z' k) 0),
      moduleCohomologyMap q (a j) (moduleCup (add_zero q) x y) =
        moduleIterate hT q j k hk z →
      moduleCohomologyMap (q + l) (a i) (moduleCup rfl x (moduleIterate hS l i j h y)) =
        (-1 : ℂ) ^ (q * l) • moduleIterate hT (q + l) i k (by omega) z := by
  induction l with
  | zero =>
    intro i j k h hk y z hz
    subst h
    rw [mul_zero,pow_zero,one_smul]
    exact hz
  | succ l ih =>
    intro i j k h hk y z hz
    let φ : (ShortComplex.mk (f i) (g i) (w i)).map (moduleTensorLeft A) ⟶
        ShortComplex.mk (f' i) (g' i) (w' i) :=
      { τ₁ := a i, τ₂ := b i, τ₃ := a (i + 1), comm₁₂ := h₁ i, comm₂₃ := h₂ i }
    have hi := ih (i + 1) j k (by omega) hk y z hz
    let u := moduleCup rfl x (moduleIterate hS l (i + 1) j (by omega) y)
    have hn := moduleCohomologyδ_naturality ((hS i).map_of_exact (moduleTensorLeft A)) (hT i) φ
      (q + l) u
    have hc := moduleCup_δ_right (hS i) rfl x (moduleIterate hS l (i + 1) j (by omega) y)
    refine (congrArg (moduleCohomologyMap (q + (l + 1)) (a i)) hc).trans ?_
    refine (map_smul (moduleCohomologyMap (q + (l + 1)) (a i)) _ _).trans ?_
    refine (congrArg ((-1 : ℂ) ^ q • ·) (hn.symm.trans
      ((congrArg (moduleCohomologyδ (hT i) (q + l)) hi).trans
        (map_smul (moduleCohomologyδ (hT i) (q + l)) _ _)))).trans ?_
    rw [smul_smul,← pow_add,show q + q * l = q * (l + 1) by ring]
    rfl

end ComplexGeometry
