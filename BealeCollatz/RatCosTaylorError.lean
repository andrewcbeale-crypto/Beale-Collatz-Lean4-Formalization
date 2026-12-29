import BealeCollatz.FejerRationalPolynomial
namespace BealeCollatz.RatCosTaylorError
open BealeCollatz.FejerRationalPolynomial
def cosRatLower16 (t : ℚ) : ℚ := ratCosTaylor16 t - 1 / 10 ^ 15
def cosRatUpper16 (t : ℚ) : ℚ := ratCosTaylor16 t + 1 / 10 ^ 15
theorem cosRatLower16_lt_upper (t : ℚ) : cosRatLower16 t < cosRatUpper16 t := by
  unfold cosRatLower16 cosRatUpper16; norm_num
theorem fejer200_offdiag_pairs_count : 200 * 199 = 39800 := by norm_num
theorem fejer200_total_taylor_rounding_lt :
    ((2 : ℚ) / 200) * ((1 : ℚ) / 200) * (39800 : ℚ) * ((1 : ℚ) / 10 ^ 15) < (1 : ℚ) / 10 ^ 14 := by
  norm_num
theorem fejer200_taylor_fits_in_margin_quota :
    ((2 : ℚ) / 200) * ((1 : ℚ) / 200) * (39800 : ℚ) * ((1 : ℚ) / 10 ^ 15) + (1 : ℚ) / 10 ^ 14 < (1 : ℚ) / 2000 := by
  norm_num
end BealeCollatz.RatCosTaylorError
