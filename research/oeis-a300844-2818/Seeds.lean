import Shared
namespace Shared

def freeY (p u : ℕ) := 1+600*p*u
def freeX (B C p u v : ℕ) := 1+p*(B*u*(2+600*p*u)+C*v*(2+600*p*v))

theorem chart (B C p u v : ℕ) (h : B+C=1225) :
    (25+12*freeX B C p u v)^2 =
    144*(freeX B C p u v)^2+B*freeY p u^2+C*freeY p v^2 := by
  unfold freeX freeY
  nlinarith only [h]

theorem scaled (B C p u v k : ℕ) (h : B+C=1225) :
    let x := freeX B C p u v
    let y := freeY p u
    let z := freeY p v
    let l := x*k^2
    IsSquare (l*x) ∧ (l*(25+12*x))^2=144*(l*x)^2+B*(l*y)^2+C*(l*z)^2 := by
  dsimp only
  refine ⟨⟨freeX B C p u v*k,by ring⟩,?_⟩
  rw [mul_pow,chart B C p u v h]
  ring

theorem units (B C p u v k : ℕ) (hp : 1<p) (hk : k%p=1) :
    let x := freeX B C p u v
    let l := x*k^2
    (l*x)%p=1 ∧ (l*freeY p u)%p=1 ∧ (l*freeY p v)%p=1 := by
  have h : 1%p=1 := Nat.mod_eq_of_lt hp
  have hx : freeX B C p u v%p=1 := by unfold freeX;rw [Nat.add_mul_mod_self_left];exact h
  have hy (i) : freeY p i%p=1 := by
    unfold freeY;rw [Nat.mul_comm 600 p,Nat.mul_assoc,Nat.add_mul_mod_self_left];exact h
  dsimp only
  have hl : (freeX B C p u v*k^2)%p=1 := by
    rw [Nat.mul_mod,hx,Nat.pow_mod,hk,one_pow,one_mul,h,h]
  exact ⟨by rw [Nat.mul_mod,hl,hx,one_mul,h], by rw [Nat.mul_mod,hl,hy,one_mul,h],
    by rw [Nat.mul_mod,hl,hy,one_mul,h]⟩
#print axioms chart
#print axioms scaled
#print axioms units
end Shared
