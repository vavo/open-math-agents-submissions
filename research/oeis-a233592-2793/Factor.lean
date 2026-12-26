import Pair
namespace Trial
open OMA.S_oeis_a233592 Sykora

theorem factor {t q A B : ℤ} (ht : 0<t) (hq : t<q) (ha : 0<A) (hb : 0<B)
    (eq : q*(t*B+(t+1)*A) = t^2*(A+2*B)) :
    ∃ C J R : ℤ, 0<C ∧ C<B ∧ 0<J ∧ 0<R ∧
      J=(B-C)*(q-t)-C ∧ R=(B-C)*A-B*C ∧ t*C=(q-t)*A ∧ J*R=C^2*(2*B-C) := by
  let h := q-t
  let C := t*B-A-h*(A+B)
  let J := (B-C)*h-C
  let R := (B-C)*A-B*C
  have hp : 0<h := by unfold h; omega
  have rel : t*C=h*A := by
    unfold C h
    linear_combination -eq
  have cp : 0<C := pos_of_mul_pos_right (rel.symm ▸ mul_pos hp ha : 0<t*C) ht.le
  have cl : C<B := by
    have : h*A<t*B := by unfold C at cp; nlinarith
    nlinarith
  have ej : A*J=C*(B*h+C) := by
    have ce : C=t*B-A-h*(A+B) := rfl
    unfold J
    linear_combination -B*rel - C*ce
  have jp : 0<J := pos_of_mul_pos_right (ej.symm ▸
    (show 0<C*(B*h+C) by positivity) : 0<A*J) ha.le
  have er : J*R=C^2*(2*B-C) := by
    have je : J=(B-C)*h-C := rfl
    unfold R
    linear_combination (B-C)*ej - B*C*je
  have rp : 0<R := pos_of_mul_pos_right (er.symm ▸
    (show 0<C^2*(2*B-C) from mul_pos (sq_pos_of_pos cp) (by omega)) : 0<J*R) jp.le
  exact ⟨C,J,R,cp,cl,jp,rp,rfl,rfl,rel,er⟩

theorem cube {t q A B : ℤ} (ht : 0<t) (hq : t<q) (ha : 0<A) (hb : 0<B)
    (eq : q*(t*B+(t+1)*A) = t^2*(A+2*B)) : A ≤ B^3-2*B+1 := by
  obtain ⟨C,J,R,cp,cl,jp,rp,je,re,_,er⟩ := factor ht hq ha hb eq
  have h₁ : A ≤ B*C+C^2*(2*B-C) := by
    nlinarith [mul_nonneg (show 0 ≤ B-C-1 by omega) ha.le,
      mul_nonneg (show 0 ≤ J-1 by omega) rp.le]
  let d := B-C-1
  have hd : 0 ≤ d := by unfold d; omega
  have hp : 0 ≤ d*(C^2+2*C*d+3*C+d^2+3*d+3) := by positivity
  unfold d at hp
  nlinarith
#print axioms cube
end Trial
