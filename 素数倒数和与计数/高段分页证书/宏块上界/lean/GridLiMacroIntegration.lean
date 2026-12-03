import GridLiMacroAll
import GlobalHighCover

namespace MertensGlobalLmo

open MertensGridEdges MertensPiPsi MertensGlobalPacked

theorem high_certified_macro_codes (t : ℕ) (ht : t < highMacros) :
    certifiedMacroLiCodes t = highCodes t :=
  certified_macro_li_codes t ht

theorem high_certified_macro_upper128 (t : ℕ) (ht : t < highMacros) :
    certifiedMacroLiUpper128 t = (upper128 (highCodes t).1, upper128 (highCodes t).2) :=
  certified_macro_li_upper128 t ht

theorem high_range_of_certified_macros
    (h : ∀ t < highMacros, ∀ i < macroWidth t,
      (certifiedMacroLiUpper128 t).1 + ((i + 1 : ℕ) : ℤ) * (certifiedMacroLiUpper128 t).2 ≤
        residual (macroIndex t + i))
    (n : ℕ) (hn : 100000692368 < n) (hn' : n ≤ 10 ^ 12) : HighMeshCount n := by
  apply high_range_of_rounded _ n hn hn'
  intro t ht i hi
  simpa only [high_certified_macro_upper128 t ht] using h t ht i hi

#print axioms high_certified_macro_upper128
#print axioms high_range_of_certified_macros

end MertensGlobalLmo
