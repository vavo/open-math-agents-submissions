import Double
open OMA.S_oeis_a088643 (row next build)
open OMA.R_oeis_a088643_R3
namespace Orbit

theorem restart {n h k p : ℕ} (hn : n=h+4*k+2) (hh : 4 ≤ h) (hk : 0 < k)
    (eq : p=n+h+1) (hp : p.Prime) (hq : (p-4).Prime) (ht : (p-6).Prime)
    (no : ¬ (p-2).Prime) (cap : ∀ q, q.Prime → q < 2*n → q ≤ p)
    (last : (2*h-1).Prime) (back : (2*h-3).Prime) :
    ∃ pre, (∀ z, z ∈ pre ↔ h-3 < z ∧ z ≤ n) ∧ row n = pre ++ row (h-3) := by
  have s := double hn hh hk eq hp hq ht no cap
  have t := advance (y:=h) s (by omega) (by omega) (by omega) (by omega)
    (by rwa [show h+(h-1)=2*h-1 by omega]) (by intro z a b _;omega)
  have v := advance (y:=h-3) t (by omega) (by omega) (by omega) (by omega)
    (by rwa [show h-3+h=2*h-3 by omega]) (by intro z a b _;omega)
  have c : Hit n (n-(h-3)) (h-3) (fun z => h-3 < z ∧ z ≤ n) :=
    same v (by omega) (by intro z;omega)
  obtain ⟨pre,e,m⟩ := c
  exact ⟨pre,m,row_restart (by omega) m e⟩

theorem transfer {n h k p : ℕ} (hn : n=h+4*k+2) (hh : 4 ≤ h) (hk : 0 < k)
    (eq : p=n+h+1) (hp : p.Prime) (hq : (p-4).Prime) (ht : (p-6).Prime)
    (no : ¬ (p-2).Prime) (cap : ∀ q, q.Prime → q < 2*n → q ≤ p)
    (last : (2*h-1).Prime) (back : (2*h-3).Prime)
    (sm : ∀ z, z ∈ row (h-3) ↔ 1 ≤ z ∧ z ≤ h-3) :
    ∀ z, z ∈ row n ↔ 1 ≤ z ∧ z ≤ n := by
  obtain ⟨pre,m,e⟩ := restart hn hh hk eq hp hq ht no cap last back
  intro z
  rw [e,List.mem_append,m,sm]
  omega
end Orbit
#print axioms Orbit.restart
#print axioms Orbit.transfer
