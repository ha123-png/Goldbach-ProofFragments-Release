import GlobalActualResidual
import GlobalWindowTree

namespace MertensGlobalLmo

open MertensGather MertensGridEdges

def rowGuard (c : ℕ → ℤ × ℤ) (word : ℤ) : Bool :=
  windowTree highMacros c 14 0 (highGuardWord word)

def rowsPass (input : Option (List ℕ)) (word : List ℕ → ℤ) (guard : ℤ → Bool) : Bool :=
  match input with
  | none => false
  | some rows => guard (word rows)

def checkedRows (c : ℕ → ℤ × ℤ) : Bool := rowsPass wholeHistograms (rawFromRows highPast) (rowGuard c)

def actualResidualWord : ℤ := (wholeHistograms.map (rawFromRows highPast)).getD 0

theorem rowsPass_sound (input : Option (List ℕ)) (word : List ℕ → ℤ) (guard : ℤ → Bool) (P : ℤ → Prop)
    (hs : ∀ rs,input=some rs → P (word rs)) (h : rowsPass input word guard=true) :
    P ((input.map word).getD 0) ∧ guard ((input.map word).getD 0)=true := by
  cases input with
  | none => contradiction
  | some rs => exact ⟨hs rs rfl,h⟩

theorem checkedRows_sound {c : ℕ → ℤ × ℤ} (hc : checkedRows c=true) :
    actualResidualWord ≡ residualWord wordBase64 (indexOf density) reducedCap
      [ZMOD (wordBase64 : ℤ)^highPast] ∧ rowGuard c actualResidualWord=true := by
  exact rowsPass_sound wholeHistograms (rawFromRows highPast) (rowGuard c)
    (fun z => z ≡ residualWord wordBase64 (indexOf density) reducedCap [ZMOD (wordBase64 : ℤ)^highPast])
    (fun rs h => rawFromRows_mod (wholeHistograms_sound h) highPast) hc

end MertensGlobalLmo

#print axioms MertensGlobalLmo.checkedRows_sound
