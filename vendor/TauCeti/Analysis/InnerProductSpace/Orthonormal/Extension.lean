/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Orthonormal/Extension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Extending orthonormal frames

In an inner product space of dimension at least four, every orthonormal pair extends to an
orthonormal four-frame (`Orthonormal.exists_fin_four_extension`). The span of an orthonormal
`(k + l)`-frame has an orthonormal basis whose first `k` vectors lie in the kernel of a given
linear map into a space of dimension at most `l`
(`Orthonormal.exists_orthonormalBasis_span_apply_castAdd_eq_zero`). In a space of dimension
`n + 1`, every unit vector is the first vector of an orthonormal basis indexed by `Fin (n + 1)`
(`TauCeti.exists_orthonormalBasis_fin_apply_zero_eq`), and more generally every orthonormal
`k`-frame consists of the first `k` vectors of an orthonormal basis indexed by `Fin n`
(`TauCeti.exists_orthonormalBasis_fin_apply_castLE_eq`). In the same way an orthonormal `k`-frame
in the span of an orthonormal `n`-frame `v` consists of the first `k` vectors of an orthonormal
`n`-frame with the span of `v` (`Orthonormal.exists_orthonormal_span_eq_apply_castLE_eq`).
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In a finite-dimensional space of dimension `n`, every orthonormal family `e` of `k` vectors
consists of the first `k` vectors of an orthonormal basis indexed by `Fin n`. -/
theorem exists_orthonormalBasis_fin_apply_castLE_eq [FiniteDimensional 𝕜 E] {k n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (hkn : k ≤ n) {e : Fin k → E} (he : Orthonormal 𝕜 e) :
    ∃ b : OrthonormalBasis (Fin n) 𝕜 E, ∀ i, b (Fin.castLE hkn i) = e i := by
  classical
  let v : Fin n → E := fun j ↦ if h : (j : ℕ) < k then e ⟨j, h⟩ else 0
  have hv : Orthonormal 𝕜 ((Set.range (Fin.castLE hkn)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    simp [v, Set.domRestrict, Subtype.ext_iff, orthonormal_iff_ite.1 he i j, Fin.ext_iff]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [hn])
  exact ⟨b, fun i ↦ (hb _ (Set.mem_range_self i)).trans (by simp [v])⟩

/-- In a space of dimension `n + 1`, every unit vector `e` is the first vector of an orthonormal
basis indexed by `Fin (n + 1)`. -/
theorem exists_orthonormalBasis_fin_apply_zero_eq {n : ℕ} (hn : Module.finrank 𝕜 E = n + 1)
    {e : E} (he : ‖e‖ = 1) : ∃ b : OrthonormalBasis (Fin (n + 1)) 𝕜 E, b 0 = e := by
  have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_eq_succ hn
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_fin_apply_castLE_eq hn (Nat.le_add_left 1 n)
    (e := fun _ : Fin 1 ↦ e) ⟨fun _ ↦ he, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  exact ⟨b, by simpa using hb 0⟩

end TauCeti

namespace Orthonormal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

end Orthonormal
