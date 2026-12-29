import Target

private lemma routSourceEffect_trace (a : Fin 5) :
    (routSourceEffect a).trace = (![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2] a : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, routSourceEffect, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Complex.real_smul, Pi.star_apply, Fin.sum_univ_three]
  fin_cases a <;> simp [routSourceRayWeight, routSourceRay] <;> norm_num

private lemma routSourceEffect_trace_re (a : Fin 5) :
    (routSourceEffect a).trace.re = ![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2] a := by
  rw [routSourceEffect_trace]
  simp

private lemma routSourceNoisyEffect_trace (u : ℝ) (a : Fin 5) :
    (routSourceNoisyEffect u a).trace = (![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2] a : ℝ) := by
  unfold routSourceNoisyEffect
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    routSourceEffect_trace, Complex.ofReal_re, Matrix.trace_one, Fintype.card_fin]
  simp only [Complex.real_smul, Nat.cast_ofNat]
  push_cast
  ring

private lemma trace_kron_mul_vecMulVec
    (A B : Matrix RoutQutrit RoutQutrit ℂ) (v : RoutBipartite → ℂ) :
    (Matrix.kroneckerMap (· * ·) A B * Matrix.vecMulVec v (star v)).trace =
      ∑ i : RoutQutrit, ∑ j : RoutQutrit, ∑ k : RoutQutrit, ∑ l : RoutQutrit,
        A i k * B j l * v (k, l) * star (v (i, j)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma trace_kron_effects_psi (a b : Fin 5) :
    (Matrix.kroneckerMap (· * ·) (routSourceEffect a) (routSourceEffect b) *
      Matrix.vecMulVec routSourceAmplitude (star routSourceAmplitude)).trace =
      (routSourceRayWeight a : ℂ) * (routSourceRayWeight b : ℂ) *
      (∑ i : RoutQutrit, ∑ j : RoutQutrit,
        routSourceRay a i * routSourceRay b j * star (routSourceAmplitude (i, j))) *
      (∑ k : RoutQutrit, ∑ l : RoutQutrit,
        star (routSourceRay a k) * star (routSourceRay b l) * routSourceAmplitude (k, l)) := by
  rw [trace_kron_mul_vecMulVec]
  simp only [routSourceEffect, Matrix.smul_apply, Matrix.vecMulVec_apply, Complex.real_smul,
    Pi.star_apply]
  rw [mul_assoc ((routSourceRayWeight a : ℂ) * (routSourceRayWeight b : ℂ))]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma trace_kron_effect_one_psi (a : Fin 5) :
    (Matrix.kroneckerMap (· * ·) (routSourceEffect a) (1 : Matrix RoutQutrit RoutQutrit ℂ) *
      Matrix.vecMulVec routSourceAmplitude (star routSourceAmplitude)).trace =
      (routSourceRayWeight a : ℂ) *
      ∑ j : RoutQutrit,
        (∑ i : RoutQutrit, routSourceRay a i * star (routSourceAmplitude (i, j))) *
        (∑ k : RoutQutrit, star (routSourceRay a k) * routSourceAmplitude (k, j)) := by
  rw [trace_kron_mul_vecMulVec]
  simp only [routSourceEffect, Matrix.smul_apply, Matrix.vecMulVec_apply, Complex.real_smul,
    Matrix.one_apply, Pi.star_apply]
  have hcollapse : ∀ i j k : RoutQutrit,
      ∑ l : RoutQutrit,
        ((routSourceRayWeight a : ℂ) * (routSourceRay a i * star (routSourceRay a k))) *
          (if j = l then (1 : ℂ) else 0) * routSourceAmplitude (k, l) *
          star (routSourceAmplitude (i, j)) =
      (routSourceRayWeight a : ℂ) *
        (routSourceRay a i * star (routSourceAmplitude (i, j))) *
        (star (routSourceRay a k) * routSourceAmplitude (k, j)) := by
    intro i j k
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro l _ hlj
      simp [Ne.symm hlj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp_rw [hcollapse]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma trace_kron_one_effect_psi (b : Fin 5) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix RoutQutrit RoutQutrit ℂ) (routSourceEffect b) *
      Matrix.vecMulVec routSourceAmplitude (star routSourceAmplitude)).trace =
      (routSourceRayWeight b : ℂ) *
      ∑ i : RoutQutrit,
        (∑ j : RoutQutrit, routSourceRay b j * star (routSourceAmplitude (i, j))) *
        (∑ l : RoutQutrit, star (routSourceRay b l) * routSourceAmplitude (i, l)) := by
  rw [trace_kron_mul_vecMulVec]
  simp only [routSourceEffect, Matrix.smul_apply, Matrix.vecMulVec_apply, Complex.real_smul,
    Matrix.one_apply, Pi.star_apply]
  have hcollapse : ∀ i j : RoutQutrit,
      ∑ k : RoutQutrit, ∑ l : RoutQutrit,
        (if i = k then (1 : ℂ) else 0) *
          ((routSourceRayWeight b : ℂ) * (routSourceRay b j * star (routSourceRay b l))) *
          routSourceAmplitude (k, l) * star (routSourceAmplitude (i, j)) =
      ∑ l : RoutQutrit,
        (routSourceRayWeight b : ℂ) *
          (routSourceRay b j * star (routSourceAmplitude (i, j))) *
          (star (routSourceRay b l) * routSourceAmplitude (i, l)) := by
    intro i j
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp; ring
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hcollapse]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma trace_one_psi :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix RoutQutrit RoutQutrit ℂ)
      (1 : Matrix RoutQutrit RoutQutrit ℂ) *
      Matrix.vecMulVec routSourceAmplitude (star routSourceAmplitude)).trace = 6 := by
  rw [Matrix.one_kronecker_one, one_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three, routSourceAmplitude]
  norm_num

private lemma trace_kron_effect_one_psi_val (a : Fin 5) :
    (Matrix.kroneckerMap (· * ·) (routSourceEffect a) (1 : Matrix RoutQutrit RoutQutrit ℂ) *
      Matrix.vecMulVec routSourceAmplitude (star routSourceAmplitude)).trace =
      (![2, 1, 1, 3 / 2, 1 / 2] a : ℂ) := by
  rw [trace_kron_effect_one_psi]
  fin_cases a <;>
    simp [routSourceRayWeight, routSourceRay, routSourceAmplitude, Fin.sum_univ_three] <;>
    norm_num

private lemma trace_kron_one_effect_psi_val (b : Fin 5) :
    (Matrix.kroneckerMap (· * ·) (1 : Matrix RoutQutrit RoutQutrit ℂ) (routSourceEffect b) *
      Matrix.vecMulVec routSourceAmplitude (star routSourceAmplitude)).trace =
      (![2, 1, 1, 3 / 2, 1 / 2] b : ℂ) := by
  rw [trace_kron_one_effect_psi]
  fin_cases b <;>
    simp [routSourceRayWeight, routSourceRay, routSourceAmplitude, Fin.sum_univ_three] <;>
    norm_num

private lemma trace_kron_effects_psi_val (a b : Fin 5) :
    (Matrix.kroneckerMap (· * ·) (routSourceEffect a) (routSourceEffect b) *
      Matrix.vecMulVec routSourceAmplitude (star routSourceAmplitude)).trace =
      (routEquation38Numerator a b / 8 : ℂ) := by
  rw [trace_kron_effects_psi]
  fin_cases a <;> fin_cases b <;>
    simp [routSourceRayWeight, routSourceRay, routSourceAmplitude, routEquation38Numerator,
      Fin.sum_univ_three] <;>
    norm_num

private lemma routSourceBorn_eq_table7 (p u : ℝ) (a b : Fin 5) :
    routSourceBorn p u a b = (routTable7 p u a b : ℂ) := by
  unfold routSourceBorn routSourceState
  rw [mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, mul_one, Matrix.trace_kronecker,
    routSourceNoisyEffect_trace, routSourceNoisyEffect_trace]
  unfold routSourceNoisyEffect
  rw [routSourceEffect_trace_re, routSourceEffect_trace_re]
  rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, add_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, trace_kron_effects_psi_val,
    trace_kron_effect_one_psi_val, trace_kron_one_effect_psi_val, trace_one_psi]
  unfold routTable7 routTable7Numerator
  fin_cases a <;> fin_cases b <;>
    simp [routEquation38Numerator, Complex.real_smul] <;>
    ring

private lemma pvm_postproc_mul
    (F : Fin 3 → Matrix RoutQutrit RoutQutrit ℂ)
    (hOrtho : ∀ i j, F i * F j = if i = j then F i else 0)
    (α β : Fin 3 → ℝ) :
    (∑ i, α i • F i) * (∑ j, β j • F j) = ∑ i, (α i * β i) • F i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hOrtho i i]
    simp [smul_smul]
  · intro j _ hji
    rw [Matrix.smul_mul, Matrix.mul_smul, hOrtho i j]
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma not_routSourceSinglePVM (u : ℝ) (hu0 : 0 < u) :
    ¬ routSourceSinglePVM (routSourceNoisyEffect u) := by
  rintro ⟨F, s, _, _, hOrtho, _, _, hRep⟩
  have hComm : routSourceNoisyEffect u 1 * routSourceNoisyEffect u 3 =
      routSourceNoisyEffect u 3 * routSourceNoisyEffect u 1 := by
    rw [hRep 1, hRep 3, pvm_postproc_mul F hOrtho, pvm_postproc_mul F hOrtho]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have hEntry := congrFun (congrFun hComm 1) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, routSourceNoisyEffect,
    routSourceEffect_trace_re] at hEntry
  simp only [routSourceEffect, routSourceRayWeight, routSourceRay,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
    Complex.real_smul, Pi.star_apply] at hEntry
  norm_num at hEntry
  have hre := congrArg Complex.re hEntry
  simp at hre
  nlinarith

theorem wishpool_solution : wishpool_target_prop := by
  let _ : PartialOrder ℂ := Complex.partialOrder
  have complex_nonneg_of_star_mul_self : ∀ z : ℂ, (0 : ℂ) ≤ star z * z := by
    intro z
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    constructor <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have complex_nonneg_add : ∀ {z w : ℂ}, (0 : ℂ) ≤ z → (0 : ℂ) ≤ w → (0 : ℂ) ≤ z + w := by
    intro z w hz hw
    rw [Complex.le_def] at hz hw ⊢
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im] at hz hw ⊢
    exact ⟨by linarith, by linarith⟩
  have complex_nonneg_real_mul : ∀ {r : ℝ} {z : ℂ}, 0 ≤ r → (0 : ℂ) ≤ z → (0 : ℂ) ≤ (r : ℂ) * z := by
    intro r z hr hz
    rw [Complex.le_def] at hz ⊢
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at hz ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have posSemidef_vecMulVec_star :
      ∀ {ι : Type} [Fintype ι] (v : ι → ℂ), (Matrix.vecMulVec v (star v)).PosSemidef := by
    intro ι _ v
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · intro x
      have hcalc : star x ⬝ᵥ (Matrix.vecMulVec v (star v)).mulVec x =
          star (∑ i : ι, star (v i) * x i) * (∑ j : ι, star (v j) * x j) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul, star_star]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hcalc]
      exact complex_nonneg_of_star_mul_self _
  have posSemidef_one :
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (1 : Matrix ι ι ℂ).PosSemidef := by
    intro ι _ _
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun x => ?_⟩
    rw [Matrix.one_mulVec]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.sum_insert ha]
      exact complex_nonneg_add (complex_nonneg_of_star_mul_self (x a)) ih
  have posSemidef_add :
      ∀ {ι : Type} [Fintype ι] {M N : Matrix ι ι ℂ},
        M.PosSemidef → N.PosSemidef → (M + N).PosSemidef := by
    intro ι _ M N hM hN
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM hN ⊢
    refine ⟨hM.1.add hN.1, fun x => ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add]
    exact complex_nonneg_add (hM.2 x) (hN.2 x)
  have posSemidef_real_smul :
      ∀ {ι : Type} [Fintype ι] {r : ℝ} (_ : 0 ≤ r) {M : Matrix ι ι ℂ} (_ : M.PosSemidef),
        (r • M).PosSemidef := by
    intro ι _ r hr M hM
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
    refine ⟨?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have h := congrFun (congrFun hM.1 i) j
      simpa [Matrix.conjTranspose_apply] using congrArg ((r : ℂ) * ·) h
    · intro x
      have h1 : star x ⬝ᵥ (r • M).mulVec x = (r : ℂ) * (star x ⬝ᵥ M.mulVec x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Complex.real_smul, Pi.star_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1]
      exact complex_nonneg_real_mul hr (hM.2 x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1
    constructor
    · unfold routSourceState
      exact posSemidef_add
        (posSemidef_real_smul (by linarith) (posSemidef_vecMulVec_star routSourceAmplitude))
        (posSemidef_real_smul (by linarith) posSemidef_one)
    · unfold routSourceState
      simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.one_apply, Complex.real_smul, Pi.star_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, routSourceAmplitude]
      norm_num
      ring
  · intro u hu0 hu1
    constructor
    · intro a
      unfold routSourceNoisyEffect
      have hEff : (routSourceEffect a).PosSemidef := by
        unfold routSourceEffect
        have hw : 0 ≤ routSourceRayWeight a := by
          fin_cases a <;> simp [routSourceRayWeight]
        exact posSemidef_real_smul hw (posSemidef_vecMulVec_star (routSourceRay a))
      have htr : 0 ≤ (routSourceEffect a).trace.re := by
        rw [routSourceEffect_trace_re]
        fin_cases a <;> simp
      exact posSemidef_add
        (posSemidef_real_smul hu0 hEff)
        (posSemidef_real_smul (by nlinarith) posSemidef_one)
    · ext i j
      simp only [Matrix.sum_apply, Fin.sum_univ_five, routSourceNoisyEffect,
        routSourceEffect_trace_re]
      simp only [routSourceEffect, routSourceRayWeight, routSourceRay,
        Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
        Complex.real_smul, Pi.star_apply]
      fin_cases i <;> fin_cases j <;> simp <;> ring
  · intro p u a b
    exact routSourceBorn_eq_table7 p u a b
  · intro u hu0 _
    exact not_routSourceSinglePVM u hu0
