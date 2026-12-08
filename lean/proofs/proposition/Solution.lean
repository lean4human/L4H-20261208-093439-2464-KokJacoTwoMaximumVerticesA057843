-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.ConceptDynamics.GraphColoring.JacoMaximumSet

open D5.S3.ConceptDynamics.GraphColoring
open D5.S0.Certificates

private theorem phiSqBounds : (5 : ℝ) / 2 < Real.goldenRatio ^ 2 ∧
    Real.goldenRatio ^ 2 < 3 := by
  have hs : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hS : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hphi : (3 : ℝ) / 2 < Real.goldenRatio ∧ Real.goldenRatio < 2 := by
    unfold Real.goldenRatio
    constructor <;> linarith
  rw [Real.goldenRatio_sq]
  constructor <;> linarith [hphi.1, hphi.2]

private theorem complementaryScale :
    (1 - Real.goldenRatio⁻¹) * Real.goldenRatio ^ 2 = 1 := by
  have h : Real.goldenRatio⁻¹ * Real.goldenRatio ^ 2 = Real.goldenRatio := by
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ Real.goldenRatio_pos.ne', one_mul]
  rw [sub_mul, one_mul, h, Real.goldenRatio_sq]
  ring

private theorem sameMaximizers (n : ℕ) :
    kokJaconian n = JacoMaximumSet.jaconian n := by
  have htable (i : ℕ) :
      kokJacoEndpoints i = JacoExponentialDominationRefutation.endpointTable i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [kokJacoEndpoints, JacoExponentialDominationRefutation.endpointTable, ih,
        kokJacoExtend, JacoExponentialDominationRefutation.extendEndpoints]
  have hdegree (v : KokJacoVertex n) :
      (kokJacoGraph n).degree v = (JacoDomPathDiameterRefutation.jaco n).degree v := by
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset]
    change kokJacoAdj v.1 w.1 ↔ JacoExponentialDominationRefutation.Adj v.1 w.1
    unfold kokJacoAdj JacoExponentialDominationRefutation.Adj
      kokJacoRight JacoExponentialDominationRefutation.jacoRight
    rw [htable v.1, htable w.1]
  have hmax : (kokJacoGraph n).maxDegree =
      (JacoDomPathDiameterRefutation.jaco n).maxDegree := by
    unfold SimpleGraph.maxDegree
    rw [show (fun v : KokJacoVertex n => (kokJacoGraph n).degree v) =
      (fun v : KokJacoVertex n => (JacoDomPathDiameterRefutation.jaco n).degree v) from
        funext hdegree]
  unfold kokJaconian JacoMaximumSet.jaconian
  congr 1
  apply Finset.filter_congr
  intro v _
  rw [hdegree, hmax]

private theorem twoMaximizersIff (n : ℕ) (hn : 2 ≤ n) :
    (kokJaconian n).card = 2 ↔ ∃ t : ℕ, 2 ≤ t ∧ (n : ℤ) = kokA057843 t := by
  let u : ℝ := ((n : ℝ) + 2) / Real.goldenRatio
  have hscale : ((n : ℝ) + 2 - u) * Real.goldenRatio ^ 2 = (n : ℝ) + 2 := by
    dsimp [u]
    rw [div_eq_mul_inv, ← mul_one_sub, mul_assoc, complementaryScale, mul_one]
  have hcard := (JacoMaximumSet.result.2.1 n hn).2.2.1
  rw [← sameMaximizers n, JacoAdditionLaw.frac, Int.fract] at hcard
  change ((kokJaconian n).card : ℤ) =
    ⌊(u - (⌊u⌋ : ℤ)) * Real.goldenRatio ^ 2⌋ + 1 at hcard
  have htwo : (kokJaconian n).card = 2 ↔
      ⌊(u - (⌊u⌋ : ℤ)) * Real.goldenRatio ^ 2⌋ = 1 := by omega
  have hwindow (f : ℤ) :
      ⌊((n : ℝ) + 2 - (f : ℝ)) * Real.goldenRatio ^ 2⌋ = (n : ℤ) + 3 ↔
        1 ≤ (u - (f : ℝ)) * Real.goldenRatio ^ 2 ∧
          (u - (f : ℝ)) * Real.goldenRatio ^ 2 < 2 := by
    rw [show ((n : ℝ) + 2 - (f : ℝ)) * Real.goldenRatio ^ 2 =
        (n : ℝ) + 2 + (u - (f : ℝ)) * Real.goldenRatio ^ 2 by linear_combination hscale,
      Int.floor_eq_iff]
    push_cast
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  rw [htwo, Int.floor_eq_iff]
  norm_num only [Int.cast_one, one_add_one_eq_two]
  constructor
  · intro h
    let t : ℤ := (n : ℤ) + 2 - ⌊u⌋
    have htFloor : ⌊(t : ℝ) * Real.goldenRatio ^ 2⌋ = (n : ℤ) + 3 := by
      simpa [t, Int.cast_sub, Int.cast_add] using (hwindow ⌊u⌋).mpr h
    have ht : 2 ≤ t := by
      by_contra! ht
      have hle : (t : ℝ) ≤ 1 := by exact_mod_cast (show t ≤ 1 by omega)
      have hp := mul_le_mul_of_nonneg_right hle (sq_nonneg Real.goldenRatio)
      have hfloor := Int.floor_le ((t : ℝ) * Real.goldenRatio ^ 2)
      rw [htFloor] at hfloor
      push_cast at hfloor
      have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [phiSqBounds.2]
    have hnat : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
    have htcast : (t.toNat : ℝ) = (t : ℝ) := by exact_mod_cast hnat
    refine ⟨t.toNat, by omega, ?_⟩
    rw [kokA057843, htcast, htFloor]
    omega
  · rintro ⟨t, -, ht⟩
    let f : ℤ := (n : ℤ) + 2 - (t : ℤ)
    have htFloor : ⌊(t : ℝ) * Real.goldenRatio ^ 2⌋ = (n : ℤ) + 3 := by
      unfold kokA057843 at ht
      omega
    have hfCast : (n : ℝ) + 2 - (f : ℝ) = t := by
      dsimp [f]
      push_cast
      ring
    have h := (hwindow f).mp (by rwa [hfCast])
    have hf : ⌊u⌋ = f := by
      rw [Int.floor_eq_iff]
      have hpos : 0 < Real.goldenRatio ^ 2 := by linarith [phiSqBounds.1]
      have hnonneg := nonneg_of_mul_nonneg_left (show 0 ≤
        (u - (f : ℝ)) * Real.goldenRatio ^ 2 by linarith [h.1]) hpos
      refine ⟨by linarith, ?_⟩
      by_contra! hge
      have hle := mul_le_mul_of_nonneg_right (show 1 ≤ u - (f : ℝ) by linarith) hpos.le
      linarith [h.2, phiSqBounds.1]
    rwa [← hf] at h

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro n hn
    exact twoMaximizersIff n (by omega)
  · intro t ht
    have ha : 2 ≤ kokA057843 t := by
      have htReal : (2 : ℝ) ≤ t := by exact_mod_cast ht
      have hm := mul_le_mul_of_nonneg_right htReal (sq_nonneg Real.goldenRatio)
      have hfloor : (5 : ℤ) ≤ ⌊(t : ℝ) * Real.goldenRatio ^ 2⌋ := by
        rw [Int.le_floor]
        push_cast
        linarith [phiSqBounds.1]
      unfold kokA057843
      omega
    let n := (kokA057843 t).toNat
    have heq : (n : ℤ) = kokA057843 t := Int.toNat_of_nonneg (by omega)
    have hn : 2 ≤ n := by omega
    exact ⟨n, hn, (twoMaximizersIff n hn).mpr ⟨t, ht, heq⟩, heq⟩
