import PlatformContract
import GlobalWindowTree
import GridLiMacroIntegration

namespace MertensFrozenAssembly

open MertensGlobalLmo MertensGridEdges MertensPiPsi

theorem count_certificates_from_residual_word (word : ℤ)
    (hword : word ≡ residualWord (2 ^ 64) (indexOf density) reducedCap
      [ZMOD ((2 : ℤ) ^ 64) ^ highPast])
    (hguard : windowTree highMacros certifiedMacroLiUpper128 14 0 (highGuardWord word) = true) :
    CountCertificates := by
  intro n hn hn'
  exact Or.inl
    (high_from_guard_word high_certified_macro_upper128 hword hguard n hn hn')

#print axioms count_certificates_from_residual_word

end MertensFrozenAssembly
