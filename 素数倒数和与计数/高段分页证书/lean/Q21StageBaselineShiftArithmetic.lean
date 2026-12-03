import Q21StageBaselineArithmetic

namespace MertensQ21StageBaseline.ShiftArithmetic

noncomputable section

open Arithmetic

private def low (mask : Nat) : Int → Nat
  | .ofNat n => n &&& mask
  | .negSucc n => mask - (n &&& mask)

private def carry (w : Nat) : Int → Int
  | .ofNat n => .ofNat (n >>> w)
  | .negSucc n => .negSucc (n >>> w)

private theorem low_at (w b : Nat) (hb : b=(1:Nat) <<< w) (z : Int) :
    low (b-1) z = (z % (b:Int)).toNat := by
  have he : b=2^w := by simpa only [Nat.shiftLeft_eq,one_mul] using hb
  have hp : 0<b := he ▸ Nat.two_pow_pos w
  have hm (a : Nat) : a &&& (b-1) = a % b := by
    rw [he,Nat.and_two_pow_sub_one_eq_mod]
  cases z with
  | ofNat a =>
    rw [low,hm]
    rfl
  | negSucc a =>
    rw [low,hm,Int.negSucc_emod a (by exact_mod_cast hp),←Int.natCast_emod]
    have ht := Nat.mod_lt a hp
    omega

private theorem carry_at (w b : Nat) (hb : b=(1:Nat) <<< w) (z : Int) :
    carry w z = z / (b:Int) := by
  have he : b=2^w := by simpa only [Nat.shiftLeft_eq,one_mul] using hb
  have hp : 0<b := he ▸ Nat.two_pow_pos w
  have hm (a : Nat) : a >>> w = a / b := by rw [he,Nat.shiftRight_eq_div_pow]
  cases z with
  | ofNat a =>
    rw [carry,hm]
    rfl
  | negSucc a =>
    rw [carry,hm,Int.negSucc_ediv a (by exact_mod_cast hp)]
    change Int.negSucc (a/b) = -((↑(a/b):Int)+1)
    omega

private def normalizeAt (w mask : Nat) : Nat → List Int → Int → List Nat
  | 0,_,_ => []
  | k+1,xs,c =>
    let z := c+xs.headD 0
    low mask z :: normalizeAt w mask k xs.tail (carry w z)

private noncomputable def fixedMask : Nat := Arithmetic.base-1

noncomputable def normalize (k : Nat) (xs : List Int) (c : Int) : List Nat :=
  normalizeAt Arithmetic.bits fixedMask k xs c

theorem normalize_eq (k : Nat) (xs : List Int) (c : Int) :
    normalize k xs c = Arithmetic.normalize k xs c := by
  induction k generalizing xs c with
  | zero => rfl
  | succ k ih =>
    let v := c+xs.headD 0
    change low (Arithmetic.base-1) v :: normalize k xs.tail (carry Arithmetic.bits v) =
      (v % (Arithmetic.base:Int)).toNat :: Arithmetic.normalize k xs.tail (v / (Arithmetic.base:Int))
    rw [low_at Arithmetic.bits Arithmetic.base rfl,carry_at Arithmetic.bits Arithmetic.base rfl,ih]

def add (k : Nat) (xs ys : List Nat) :=
  normalize k (zipColumns (asInts xs) (asInts ys)) 0

def sub (k : Nat) (xs ys : List Nat) :=
  normalize k (zipColumns (asInts xs) (scaleCols (-1) (asInts ys))) 0

def mul (k : Nat) (xs ys : List Nat) :=
  normalize k (convolution (asInts xs) (asInts ys)) 0

def scale (k : Nat) (v : Int) (xs : List Nat) :=
  normalize k (scaleCols v (asInts xs)) 0

theorem add_eq (k : Nat) (xs ys : List Nat) : add k xs ys = Arithmetic.add k xs ys :=
  normalize_eq _ _ _

theorem sub_eq (k : Nat) (xs ys : List Nat) : sub k xs ys = Arithmetic.sub k xs ys :=
  normalize_eq _ _ _

theorem mul_eq (k : Nat) (xs ys : List Nat) : mul k xs ys = Arithmetic.mul k xs ys :=
  normalize_eq _ _ _

theorem scale_eq (k : Nat) (z : Int) (xs : List Nat) : scale k z xs = Arithmetic.scale k z xs :=
  normalize_eq _ _ _

def numerator (k j : Nat) (p : Nat → List Nat) : List Nat :=
  let x := p 1
  let x2 := mul k x x
  let x3 := mul k x2 x
  match j with
  | 2 => scale k 60 (sub k x2 (p 2))
  | 3 => scale k 40 (sub k x3 (p 3))
  | 4 => scale k 5 (sub k (sub k (add k (scale k 3 (mul k x2 x2)) (scale k 6 (mul k x2 (p 2))))
      (scale k 3 (mul k (p 2) (p 2)))) (scale k 6 (p 4)))
  | 5 => sub k (sub k (add k (add k (scale k 4 (mul k x3 x2)) (scale k 20 (mul k x3 (p 2))))
      (scale k 20 (mul k x2 (p 3)))) (scale k 20 (mul k (p 2) (p 3)))) (scale k 24 (p 5))
  | _ => scale k 0 x

theorem numerator_eq (k j : Nat) (p : Nat → List Nat) :
    numerator k j p = Arithmetic.numerator k j p := by
  rcases j with _|_|_|_|_|_|j <;> simp only [numerator,add_eq,sub_eq,mul_eq,scale_eq] <;> rfl

def mixedNumerator (k j : Nat) (p : Nat → List Nat) (big : List Nat) :=
  mul k (numerator k j p) big

theorem mixedNumerator_eq (k j : Nat) (p : Nat → List Nat) (big : List Nat) :
    mixedNumerator k j p big = Arithmetic.mixedNumerator k j p big := by
  rw [mixedNumerator,mul_eq,numerator_eq]
  rfl

end
end MertensQ21StageBaseline.ShiftArithmetic

#print axioms MertensQ21StageBaseline.ShiftArithmetic.normalize_eq
#print axioms MertensQ21StageBaseline.ShiftArithmetic.numerator_eq
#print axioms MertensQ21StageBaseline.ShiftArithmetic.mixedNumerator_eq
