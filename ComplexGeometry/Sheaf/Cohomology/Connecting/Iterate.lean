module

public import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic

/-!
# Iterated connecting maps

Short exact sequences `Z i → Y i → Z (i+1)` of modules over holomorphic functions
give iterated connecting maps from degree zero of `Z j` to degree `n` of `Z i`,
where `i + n = j`. They are natural for maps of such families, also when the
index of the target is shifted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {Z Y : ℕ → SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {f : ∀ i, Z i ⟶ Y i} {g : ∀ i, Y i ⟶ Z (i + 1)} {w : ∀ i, f i ≫ g i = 0}

/-- The iterated connecting map from degree zero of `Z j` to degree `n` of `Z i`. -/
def moduleIterate (hS : ∀ i, (ShortComplex.mk (f i) (g i) (w i)).ShortExact) :
    ∀ (n i j : ℕ), i + n = j → (moduleCohomology (Z j) 0 →ₗ[ℂ] moduleCohomology (Z i) n)
  | 0, i, _, rfl => LinearMap.id
  | n + 1, i, j, h => (moduleCohomologyδ (hS i) n).comp (moduleIterate hS n (i + 1) j (by omega))

variable (hS : ∀ i, (ShortComplex.mk (f i) (g i) (w i)).ShortExact)

theorem moduleIterate_zero (i : ℕ) (x : moduleCohomology (Z i) 0) :
    moduleIterate hS 0 i i rfl x = x := rfl

theorem moduleIterate_succ (n i j : ℕ) (h : i + (n + 1) = j) (x : moduleCohomology (Z j) 0) :
    moduleIterate hS (n + 1) i j h x =
      moduleCohomologyδ (hS i) n (moduleIterate hS n (i + 1) j (by omega) x) := rfl

variable {Z' Y' : ℕ → SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {f' : ∀ i, Z' i ⟶ Y' i} {g' : ∀ i, Y' i ⟶ Z' (i + 1)} {w' : ∀ i, f' i ≫ g' i = 0}
  (hT : ∀ i, (ShortComplex.mk (f' i) (g' i) (w' i)).ShortExact)

/-- Iterated connecting maps commute with a map of families of short exact
sequences that shifts the index by `l`. -/
theorem moduleIterate_map (l : ℕ) (a : ∀ i, Z i ⟶ Z' (l + i)) (b : ∀ i, Y i ⟶ Y' (l + i))
    (h₁ : ∀ i, a i ≫ f' (l + i) = f i ≫ b i) (h₂ : ∀ i, b i ≫ g' (l + i) = g i ≫ a (i + 1))
    (n : ℕ) : ∀ (i j : ℕ) (h : i + n = j) (x : moduleCohomology (Z j) 0),
      moduleCohomologyMap n (a i) (moduleIterate hS n i j h x) =
        moduleIterate hT n (l + i) (l + j) (by omega) (moduleCohomologyMap 0 (a j) x) := by
  induction n with
  | zero =>
    intro i j h x
    subst h
    rfl
  | succ n ih =>
    intro i j h x
    let φ : ShortComplex.mk (f i) (g i) (w i) ⟶
        ShortComplex.mk (f' (l + i)) (g' (l + i)) (w' (l + i)) :=
      { τ₁ := a i, τ₂ := b i, τ₃ := a (i + 1), comm₁₂ := h₁ i, comm₂₃ := h₂ i }
    refine (moduleCohomologyδ_naturality (hS i) (hT (l + i)) φ n
      (moduleIterate hS n (i + 1) j (by omega) x)).symm.trans ?_
    exact congrArg (moduleCohomologyδ (hT (l + i)) n) (ih (i + 1) j (by omega) x)

/-- Iterated connecting maps commute with a map of families of short exact sequences. -/
theorem moduleIterate_naturality (a : ∀ i, Z i ⟶ Z' i) (b : ∀ i, Y i ⟶ Y' i)
    (h₁ : ∀ i, a i ≫ f' i = f i ≫ b i) (h₂ : ∀ i, b i ≫ g' i = g i ≫ a (i + 1))
    (n : ℕ) : ∀ (i j : ℕ) (h : i + n = j) (x : moduleCohomology (Z j) 0),
      moduleCohomologyMap n (a i) (moduleIterate hS n i j h x) =
        moduleIterate hT n i j h (moduleCohomologyMap 0 (a j) x) := by
  induction n with
  | zero =>
    intro i j h x
    subst h
    rfl
  | succ n ih =>
    intro i j h x
    let φ : ShortComplex.mk (f i) (g i) (w i) ⟶ ShortComplex.mk (f' i) (g' i) (w' i) :=
      { τ₁ := a i, τ₂ := b i, τ₃ := a (i + 1), comm₁₂ := h₁ i, comm₂₃ := h₂ i }
    refine (moduleCohomologyδ_naturality (hS i) (hT i) φ n
      (moduleIterate hS n (i + 1) j (by omega) x)).symm.trans ?_
    exact congrArg (moduleCohomologyδ (hT i) n) (ih (i + 1) j (by omega) x)

end ComplexGeometry
