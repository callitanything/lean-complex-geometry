/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Symbol/Topology.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Analysis.Normed.Module.Seminorm.WeightedSup
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality

/-!
# The topology of the symbol classes `S^m_{1,0}`

For a compact set `K` of positions and words `α`, `β` of coordinate indices, the seminorm
`TauCeti.Symbol.seminorm K α β a` of a symbol `a` of order `m` is the best constant `C` in the
estimate

`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` for `x ∈ K` and all `ξ`,

which the definition of `TauCeti.Symbol` asserts to be finite. These seminorms make
`TauCeti.Symbol n V W m` a locally convex topological vector space over `ℂ`; it is Hausdorff and,
since the closed balls of integer radius already define the same topology
(`TauCeti.Symbol.withSeminorms_closedBall`), first countable. Convergence in this topology is
convergence of all mixed derivatives, uniformly for positions in compact sets after division by
the weight `⟨ξ⟩^(m - |β|)`. Continuity of a parameter family `t ↦ a_t` of symbols, as used for
continuous symbol homotopies and parametric asymptotic sums, is continuity into this space.

The main results are:

* `TauCeti.Symbol.le_seminorm`, `TauCeti.Symbol.seminorm_le_iff`: the seminorm is the best
  constant of the estimate;
* `TauCeti.Symbol.withSeminorms`: the topology on `TauCeti.Symbol n V W m` is the one induced by
  the family `TauCeti.Symbol.seminormFamily` of all these seminorms;
* `TauCeti.Symbol.seminorm_le_of_coefficient_eq_zero`: a symbol vanishing at large frequencies
  has, in every order, seminorms bounded by those in its own order;
* `TauCeti.Symbol.continuous_of_coefficient_eq_zero`: hence re-reading the values of a continuous
  linear map, all vanishing at large frequencies, in another order keeps it continuous, and
  `TauCeti.Symbol.continuous_of_coefficient_eq_of_coefficient_eq_zero` does the same for a
  continuous family;
* `TauCeti.Symbol.continuous_inclusion`, `TauCeti.Symbol.continuous_frequencyDeriv`,
  `TauCeti.Symbol.continuous_spatialDeriv`: order inclusions and derivatives are continuous, with
  the exact seminorm identities `TauCeti.Symbol.seminorm_frequencyDeriv` and
  `TauCeti.Symbol.seminorm_spatialDeriv`;
* `TauCeti.Symbol.seminorm_map_le`, `TauCeti.Symbol.continuous_map`: the image `a ↦ a.map Φ`
  under a continuous linear map `Φ` of the coefficients, such as the passage to a scalar entry
  (`TauCeti.Symbol.entryMap`), multiplies each seminorm by at most `C` when `‖Φ T‖ ≤ C ‖T‖`, so it
  is continuous;
* `TauCeti.Symbol.inclusionCLM`, `TauCeti.Symbol.frequencyDerivCLM`,
  `TauCeti.Symbol.spatialDerivCLM`: these operations as continuous linear maps;
* `TauCeti.Symbol.mixedDerivCLM`, `TauCeti.Symbol.continuous_mixedDeriv`: every mixed derivative
  at a point is a continuous linear function of the symbol;
* `TauCeti.Symbol.continuous_of_seminorm_sub_le`: a family of symbols is continuous when the
  seminorms of its differences are dominated by seminorms of the differences of a continuous
  family;
* `TauCeti.Symbol.tendsto_inclusion_of_eventually_bound`: symbols of order `m` with eventually
  uniform estimates converge in every larger order `m' > m` once they converge at bounded
  frequencies;
* `TauCeti.Symbol.tendsto_inclusion_of_continuousAt_mixedDeriv`: a parameter family of symbols of
  order `m` with jointly continuous mixed derivatives and locally uniform estimates converges in
  the symbols of every order `m' > m`;
* `TauCeti.Symbol.isUniform_iff_bddAbove_seminorm`: a symbol is uniform exactly when its seminorms
  are bounded independently of the compact set.
* `TauCeti.Symbol.seminorm_comp_le`: the Leibniz estimate bounding the seminorms of a composition
  `b ∘ a` by sums of products of seminorms of `b` and `a`, so that compositions of families with
  uniformly bounded seminorms have uniformly bounded seminorms
  (`TauCeti.Symbol.exists_seminorm_comp_le`), and composition on the left with a fixed symbol
  preserves bounds by finitely many seminorms
  (`TauCeti.Symbol.exists_seminorm_comp_le_sum_seminorm`);
* `TauCeti.Symbol.continuous_comp`: composition of symbols is jointly continuous, so the
  composition of two continuous parameter families is continuous (`Continuous.symbol_comp`);
  with one factor fixed it is a continuous linear map (`TauCeti.Symbol.compLeftCLM`,
  `TauCeti.Symbol.compRightCLM`);
* `TauCeti.Symbol.continuous_smulLeft`: multiplication by a smooth function of the position, the
  composition with a fixed symbol of order `0`, is continuous.

On a nonempty compact set, the constant symbol `T` has seminorm `‖T‖` without derivatives; with
any derivative its seminorms vanish (`TauCeti.Symbol.seminorm_const_nil_nil`,
`TauCeti.Symbol.seminorm_const_eq_zero`). On every compact set its seminorms are at most `‖T‖`
(`TauCeti.Symbol.seminorm_const_le`).

The seminorms are the best constants `Seminorm.weightedSup` of these weighted estimates, as for
Mathlib's seminorms of the Schwartz space (`SchwartzMap.seminorm`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Definition 7.8.1:
  symbol classes with constants depending on a compact set of positions, whose best constants
  are the seminorms used here.
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.15).
-/

public section

noncomputable section

open TopologicalSpace (Compacts)

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m m' : ℝ}

section Seminorm

/-- The mixed derivative `a ↦ ∂_x^α ∂_ξ^β a(x, ξ)` at a fixed point, as a linear map. -/
private def mixedDerivLinearMap (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    Symbol n V W m →ₗ[ℂ] V →L[ℂ] W where
  toFun a := mixedDeriv α β a.coefficient x ξ
  map_add' a b := mixedDeriv_add a.contDiff_coefficient b.contDiff_coefficient α β x ξ
  map_smul' c _ := mixedDeriv_const_smul c α β x ξ

/-- The seminorm `p_{K,α,β}` on the symbols of order `m`: the best constant `C` in the estimate
`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` for all positions `x ∈ K` and all frequencies `ξ`,
where `⟨ξ⟩^t = (1 + ‖ξ‖²)^(t/2)`. -/
protected def seminorm (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    Seminorm ℂ (Symbol n V W m) :=
  Seminorm.weightedSup (fun i : K × CoordinateSpace n => mixedDerivLinearMap α β i.1 i.2)
    (fun i => (1 + ‖i.2‖ ^ 2) ^ ((m - β.length) / 2)) (fun i => rpow_weight_pos i.2 _)

/-- Every symbol satisfies the weighted estimates defining `Symbol.seminorm K α β`. -/
private theorem exists_bound_mixedDerivLinearMap (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (a : Symbol n V W m) :
    ∃ C, ∀ i : K × CoordinateSpace n,
      ‖mixedDerivLinearMap α β i.1 i.2 a‖ ≤ C * (1 + ‖i.2‖ ^ 2) ^ ((m - β.length) / 2) :=
  let ⟨C, _, h⟩ := a.exists_bound K K.isCompact α β; ⟨C, fun i => h i.1 i.1.property i.2⟩

/-- The seminorm `p_{K,α,β}(a)` bounds `‖∂_x^α ∂_ξ^β a(x, ξ)‖ / ⟨ξ⟩^(m - |β|)` for `x ∈ K`. -/
theorem le_seminorm (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (a : Symbol n V W m) {x : CoordinateSpace n} (hx : x ∈ K) (ξ : CoordinateSpace n) :
    ‖mixedDeriv α β a.coefficient x ξ‖ ≤
      Symbol.seminorm K α β a * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
  Seminorm.norm_le_weightedSup (fun i : K × CoordinateSpace n => mixedDerivLinearMap α β i.1 i.2)
    _ _ (exists_bound_mixedDerivLinearMap K α β) a (⟨x, hx⟩, ξ)

/-- A constant in the estimate of `∂_x^α ∂_ξ^β a` on `K` bounds the seminorm `p_{K,α,β}(a)`. -/
theorem seminorm_le_bound (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (a : Symbol n V W m) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :
    Symbol.seminorm K α β a ≤ C :=
  Seminorm.weightedSup_le _ _ _ hC fun i => h i.1 i.1.property i.2

/-- Viewing a symbol of order `m` as one of order `m' ≥ m` does not increase its seminorms. -/
theorem seminorm_inclusion_le (h : m ≤ m') (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (a : Symbol n V W m) :
    Symbol.seminorm K α β (inclusion h a) ≤ Symbol.seminorm K α β a := by
  refine seminorm_le_bound K α β _ (apply_nonneg _ _) fun x hx ξ => ?_
  rw [coefficient_inclusion]
  refine (le_seminorm K α β a hx ξ).trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _))
  exact rpow_weight_le_rpow_weight ξ (by linarith)

/-- The seminorms of the frequency derivative `∂_{ξ_j} a` are seminorms of `a` with one more
frequency derivative. -/
@[simp]
theorem seminorm_frequencyDeriv (j : Fin n) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (a : Symbol n V W m) :
    Symbol.seminorm K α β (frequencyDeriv j a) = Symbol.seminorm K α (β ++ [j]) a := by
  refine le_antisymm (seminorm_le_bound K α β _ (apply_nonneg _ _) fun x hx ξ => ?_)
    (seminorm_le_bound K α _ a (apply_nonneg _ _) fun x hx ξ => ?_)
  · rw [mixedDeriv_frequencyDeriv, order_sub_one_sub_length m β j]
    exact le_seminorm K α (β ++ [j]) a hx ξ
  · rw [← mixedDeriv_frequencyDeriv, ← order_sub_one_sub_length m β j]
    exact le_seminorm K α β (frequencyDeriv j a) hx ξ

end Seminorm

section Topology

variable (n V W m) in
/-- The family of all seminorms `p_{K,α,β}` on the symbols of order `m`, indexed by the compact
sets `K` of positions and the words `α`, `β` of coordinate indices. -/
def seminormFamily :
    SeminormFamily ℂ (Symbol n V W m)
      (Compacts (CoordinateSpace n) × List (Fin n) × List (Fin n)) :=
  fun i => Symbol.seminorm i.1 i.2.1 i.2.2

@[simp]
theorem seminormFamily_apply (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    seminormFamily n V W m (K, α, β) = Symbol.seminorm K α β := (rfl)

/-- The topology of the symbol class: the locally convex topology of the seminorms
`p_{K,α,β}`. -/
instance instTopologicalSpace : TopologicalSpace (Symbol n V W m) :=
  (seminormFamily n V W m).moduleFilterBasis.topology'

/-- The topology of the symbol class is induced by the seminorms `p_{K,α,β}`. -/
theorem withSeminorms : WithSeminorms (seminormFamily n V W m) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (Symbol n V W m) :=
  (seminormFamily n V W m).addGroupFilterBasis.isTopologicalAddGroup

/-- Order inclusions are continuous. -/
theorem continuous_inclusion (h : m ≤ m') :
    Continuous (inclusion (n := n) (V := V) (W := W) h) :=
  WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
    fun ⟨K, α, β⟩ => ⟨{(K, α, β)}, 1, fun a => by
      simpa using seminorm_inclusion_le h K α β a⟩

/-- Frequency derivatives are continuous. -/
theorem continuous_frequencyDeriv (j : Fin n) :
    Continuous (frequencyDeriv (n := n) (V := V) (W := W) (m := m) j) :=
  WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
    fun ⟨K, α, β⟩ => ⟨{(K, α, β ++ [j])}, 1, fun a => by simp⟩

/-- The frequency derivative `frequencyDeriv j` as a continuous linear map. -/
def frequencyDerivCLM (j : Fin n) : Symbol n V W m →L[ℂ] Symbol n V W (m - 1) where
  toLinearMap := frequencyDeriv j
  cont := continuous_frequencyDeriv j

@[simp]
theorem frequencyDerivCLM_apply (j : Fin n) (a : Symbol n V W m) :
    frequencyDerivCLM j a = frequencyDeriv j a := (rfl)

variable (n V W m) in
/-- The mixed derivative `a ↦ ∂_x^α ∂_ξ^β a(x, ξ)` at a fixed point, as a continuous linear map
on the symbols of order `m`; in particular the value `a ↦ a(x, ξ)` for `α = β = []`. -/
def mixedDerivCLM (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    Symbol n V W m →L[ℂ] V →L[ℂ] W :=
  { toLinearMap := mixedDerivLinearMap α β x ξ
    cont := WithSeminorms.continuous_of_isBounded withSeminorms (norm_withSeminorms ℂ _) _
      (Seminorm.IsBounded.of_real fun _ => ⟨{({x}, α, β)},
        (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2), fun a => by
          simpa [mixedDerivLinearMap, mul_comm] using le_seminorm {x} α β a rfl ξ⟩) }

@[simp]
theorem mixedDerivCLM_apply (α β : List (Fin n)) (x ξ : CoordinateSpace n) (a : Symbol n V W m) :
    mixedDerivCLM n V W m α β x ξ a = mixedDeriv α β a.coefficient x ξ := (rfl)

section LargerOrder

open Filter Topology

variable {Y : Type*} [TopologicalSpace Y] {b : Y → Symbol n V W m} {y₀ : Y}

end LargerOrder

end Topology

section Comp

open Filter Topology

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- The Leibniz estimate for the seminorms of a composition: `p_{K,α,β}(b ∘ a)` is at most the sum,
over the splittings of `α` and `β` into complementary subwords, of the products
`p_{K,α₁,β₁}(b) p_{K,α₂,β₂}(a)`. -/
theorem seminorm_comp_le (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (b : Symbol n W U m') (a : Symbol n V W m) :
    Symbol.seminorm K α β (b.comp a) ≤
      (β.sublists'.revzip.map fun t => (α.sublists'.revzip.map fun s =>
        Symbol.seminorm K s.1 t.1 b * Symbol.seminorm K s.2 t.2 a).sum).sum := by
  refine seminorm_le_bound K α β _ (List.sum_nonneg fun _ h => ?_) fun x hx ξ => ?_
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
    exact List.sum_nonneg fun _ h' => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 h'
      exact mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  · have hc : (b.comp a).coefficient = fun p => (b.coefficient p).comp (a.coefficient p) :=
      funext (coefficient_comp b a)
    rw [hc]
    exact norm_mixedDeriv_comp_le b.contDiff_coefficient a.contDiff_coefficient
      (fun s t => le_seminorm K s t b hx ξ) (fun s t => le_seminorm K s t a hx ξ) α β

/-- If all products `p_{K,α₁,β₁}(b_i) p_{K,α₂,β₂}(a_i)` tend to zero, then so does
`p_{K,α,β}(b_i ∘ a_i)`, by the Leibniz estimate `seminorm_comp_le`. -/
private theorem tendsto_seminorm_comp {ι : Type*} {l : Filter ι} (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) {b : ι → Symbol n W U m'} {a : ι → Symbol n V W m}
    (h : ∀ s₁ t₁ s₂ t₂, Tendsto (fun i =>
      Symbol.seminorm K s₁ t₁ (b i) * Symbol.seminorm K s₂ t₂ (a i)) l (𝓝 0)) :
    Tendsto (fun i => Symbol.seminorm K α β ((b i).comp (a i))) l (𝓝 0) := by
  refine squeeze_zero (fun _ => apply_nonneg _ _) (fun i => seminorm_comp_le K α β (b i) (a i)) ?_
  have := tendsto_list_sum (a := fun _ => (0 : ℝ)) β.sublists'.revzip fun t _ => by
    simpa using tendsto_list_sum (a := fun _ => (0 : ℝ)) α.sublists'.revzip
      fun s _ => h s.1 t.1 s.2 t.2
  simpa using this

/-- Composition of symbols is jointly continuous for the symbol topologies. -/
theorem continuous_comp :
    Continuous fun p : Symbol n W U m' × Symbol n V W m => p.1.comp p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds]
  rintro ⟨K, α, β⟩ ε hε
  have hb : ∀ s t, Tendsto (fun p : Symbol n W U m' × Symbol n V W m =>
      Symbol.seminorm K s t (p.1 - p₀.1)) (𝓝 p₀) (𝓝 0) := fun s t =>
    ((withSeminorms.continuous_seminorm (K, s, t)).comp
      (continuous_fst.sub continuous_const)).tendsto' p₀ 0 (by simp)
  have ha : ∀ s t, Tendsto (fun p : Symbol n W U m' × Symbol n V W m =>
      Symbol.seminorm K s t (p.2 - p₀.2)) (𝓝 p₀) (𝓝 0) := fun s t =>
    ((withSeminorms.continuous_seminorm (K, s, t)).comp
      (continuous_snd.sub continuous_const)).tendsto' p₀ 0 (by simp)
  -- `b ∘ a - b₀ ∘ a₀ = (b - b₀) ∘ (a - a₀) + (b - b₀) ∘ a₀ + b₀ ∘ (a - a₀)`.
  have h₁ := tendsto_seminorm_comp K α β fun s₁ t₁ s₂ t₂ => by
    simpa using (hb s₁ t₁).mul (ha s₂ t₂)
  have h₂ := tendsto_seminorm_comp K α β (a := fun _ => p₀.2) fun s₁ t₁ s₂ t₂ => by
    simpa using (hb s₁ t₁).mul_const (Symbol.seminorm K s₂ t₂ p₀.2)
  have h₃ := tendsto_seminorm_comp K α β (b := fun _ => p₀.1) fun s₁ t₁ s₂ t₂ => by
    simpa using (ha s₂ t₂).const_mul (Symbol.seminorm K s₁ t₁ p₀.1)
  have key : Tendsto (fun p : Symbol n W U m' × Symbol n V W m =>
      Symbol.seminorm K α β (p.1.comp p.2 - p₀.1.comp p₀.2)) (𝓝 p₀) (𝓝 0) := by
    refine squeeze_zero (fun _ => apply_nonneg _ _) (fun p => ?_) (by
      simpa using (h₁.add h₂).add h₃)
    have hp : p.1.comp p.2 - p₀.1.comp p₀.2 =
        (p.1 - p₀.1).comp (p.2 - p₀.2) + (p.1 - p₀.1).comp p₀.2 + p₀.1.comp (p.2 - p₀.2) := by
      simp only [sub_comp, comp_sub]
      abel
    rw [hp]
    exact (map_add_le_add _ _ _).trans (add_le_add_left (map_add_le_add _ _ _) _)
  simpa using (tendsto_order.1 key).2 ε hε

/-- The pointwise composition of two continuous families of symbols is a continuous family of
symbols. -/
@[continuity, fun_prop]
theorem _root_.Continuous.symbol_comp {X : Type*} [TopologicalSpace X] {b : X → Symbol n W U m'}
    {a : X → Symbol n V W m} (hb : Continuous b) (ha : Continuous a) :
    Continuous fun x => (b x).comp (a x) :=
  continuous_comp.comp (hb.prodMk ha)

end Comp

section SmulLeft

open scoped ContDiff

end SmulLeft

end Symbol

end TauCeti
