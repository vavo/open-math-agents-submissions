import Uniform
namespace Escape
variable {T : ℕ → ℕ → ℕ}

/-- Read down a column in decreasing row order using rows in (m,R]. -/
def Reads (T : ℕ → ℕ → ℕ) (m R y : ℕ) : List ℕ → Prop
  | [] => True
  | c::w => ∃ p : ℕ, m<p ∧ p≤R ∧ T p y=c ∧ Reads T m (p-1) y w

lemma Reads.mono {w : List ℕ} {m r s y : ℕ} (h : Reads T m r y w)
    (hrs : r≤s) : Reads T m s y w := by
  cases w with
  | nil => trivial
  | cons c w =>
    obtain ⟨p,hp,hr,e,t⟩ := h
    exact ⟨p,hp,hr.trans hrs,e,t⟩

theorem words (h : Good T) (w : List ℕ) (m l : ℕ) :
    ∃ R : ℕ, ∀ N : ℕ, ∃ y : ℕ, N≤y ∧ y≤N+R ∧
      ∀ j≤l, Reads T m R (y+j) w := by
  induction w with
  | nil => exact ⟨0,fun N => ⟨N,le_rfl,le_rfl, fun _ _ => trivial⟩⟩
  | cons c w ih =>
    obtain ⟨A,ha⟩ := ih
    obtain ⟨B,hb⟩ := strip h (c+1) (m+A+l)
    refine ⟨A+B,?_⟩
    intro N
    obtain ⟨x,hx,hx',gx⟩ := hb N
    obtain ⟨y,hy,hy',gy⟩ := ha x
    refine ⟨y,by omega,by omega,?_⟩
    intro j hj
    obtain ⟨p,hp,hp',e⟩ := gx (y+j-x) (by omega) c (by omega)
    rw [show x+(y+j-x)=y+j by omega] at e
    exact ⟨p,by omega,by omega,e,(gy j hj).mono (by omega)⟩

/-- At any prescribed distance down an arithmetic progression, a bounded
further distance suffices for a column reading w above its diagonal. -/
theorem across (h : Good T) (w : List ℕ) (m a b : ℕ) (hb : 0<b) :
    ∃ R : ℕ, ∀ n : ℕ, ∃ t : ℕ, n≤t ∧ t≤n+(R+R+2) ∧ R < a+b*t ∧
      Reads T m R (a+b*t) w := by
  obtain ⟨A,ha⟩ := words h w m b
  refine ⟨A,?_⟩
  intro n
  obtain ⟨y,hy,hy',gy⟩ := ha (a+b*n+A+1)
  let t := (y-a)/b+1
  have ht : y<a+b*t ∧ a+b*t≤y+b := by
    have hz := Nat.mod_add_div (y-a) b
    have hr := Nat.mod_lt (y-a) hb
    unfold t
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hn : n≤t := by
    by_contra! e
    have := Nat.mul_le_mul_left b e.le
    omega
  have hx : t≤n+(A+A+2) := by
    by_contra! e
    have hq := Nat.le_mul_of_pos_left (A+A+2) hb
    have hh := Nat.mul_le_mul_left b (show n+(A+A+2)+1 ≤ t by omega)
    rw [Nat.mul_add, Nat.mul_one,Nat.mul_add] at hh
    omega
  have he := gy (a+b*t-y) (by omega)
  rw [show y+(a+b*t-y)=a+b*t by omega] at he
  exact ⟨t,hn,hx,by omega,he⟩

#print axioms words
#print axioms across
end Escape
