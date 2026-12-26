import Chamber
namespace PrimeWalk

def strip (n x : ℕ) := {u : ℕ | 1 ≤ u ∧ u ≤ n ∧ u ≠ x}

def Layers := ∀ n : ℕ, 2 ≤ n → ∃ p h : ℕ, p.Prime ∧ p = n+h+1 ∧ h < n ∧ p%2=1 ∧
  (∀ q, q.Prime → q < 2*n → q ≤ p) ∧
  ∀ y : ℕ, h < y → y ≤ n → y%2 ≠ n%2 → 1 < y → ∃ v, 1 ≤ v ∧ v ≤ h ∧ (y+v).Prime

lemma restrict {n x h z : ℕ} {a : ℕ → ℕ} (A : Stable (strip n x) a)
    (sub : strip h z ⊆ strip n x)
    (closed : ∀ u ∈ strip h z, 0 < a u → a u ∈ strip h z) :
    Stable (strip h z) a := by
  constructor
  · intro u hu pos
    exact ⟨closed _ hu pos,(A.pair (sub hu) pos).2⟩
  · exact fun hu hv ne edge lt => A.prefer (sub hu) (sub hv) ne edge lt

theorem oneHole (layers : Layers) (n x : ℕ) (par : x%2 = n%2)
    {a : ℕ → ℕ} (A : Stable (strip n x) a) (u : ℕ)
    (mem : u ∈ strip n x) (big : 1 < u) : 0 < a u := by
  induction n using Nat.strong_induction_on generalizing x u with
  | h n ih =>
    obtain ⟨p,h,prime,eq,lt,odd,cap,room⟩ := layers n (by have := mem.2.1;omega)
    have even : h%2=n%2 := by omega
    have bound {i} (m : i ∈ strip n x) : a i + i ≤ p := by
      by_cases pos : 0 < a i
      · obtain ⟨⟨_,le,_⟩,ne,pr,_⟩ := A.pair m pos
        rw [Nat.add_comm]
        exact cap _ pr (by have := m.2.1;omega)
      have := m.2.1;omega
    have top {i} (m : i ∈ strip n x) (high : h < i) (ok : p-i ≠ x) : a i = p-i := by
      have z := m.2.1
      have l := bound m
      have g : p-i ∈ strip n x := ⟨by omega,by omega,ok⟩
      have j := bound g
      by_contra ne
      have pref := A.prefer m g (by omega) (by rwa [show i+(p-i)=p by omega]) (by omega)
      obtain ⟨_,_,_,back⟩ := A.pair g (by omega)
      rw [show a (p-i) = i by omega] at back
      contradiction
    have bridge {i} (m : i ∈ strip n x) (low : i ≤ h) (high : h < a i) :
        a i = p-x ∧ h < x ∧ x ≤ n := by
      obtain ⟨v,_,_,back⟩ := A.pair m (by omega)
      have z := v.2.1
      by_cases b : p-a i = x
      · omega
      have := top v high b
      omega
    have mu := mem.2.1
    by_cases high : h < u
    · by_cases ok : p-u ≠ x
      · have := top mem high ok;omega
      obtain ⟨v,vp,vl,edge⟩ := room u high mu (by omega) big
      have mv : v ∈ strip n x := ⟨vp,by omega,by omega⟩
      by_contra! bad
      have pref := A.prefer mem mv (by omega) edge (by omega)
      have := bridge mv vl (by omega)
      obtain ⟨_,_,_,back⟩ := A.pair mv (by omega)
      rw [show a v = u by omega] at back
      omega
    by_cases jump : ∃ w ∈ strip n x, w ≤ h ∧ h < a w
    · obtain ⟨w,m,wl,wh⟩ := jump
      obtain ⟨link,xx,_⟩ := bridge m wl wh
      obtain ⟨_,_,pr,back⟩ := A.pair m (by omega)
      have := pr.eq_two_or_odd
      have sub : strip h w ⊆ strip n x := by
        rintro z ⟨b,c,_⟩
        exact ⟨b,by omega,by omega⟩
      have closed (z) (hz : z ∈ strip h w) (pos : 0 < a z) : a z ∈ strip h w := by
        obtain ⟨⟨b,_,_⟩,_,_,bk⟩ := A.pair (sub hz) pos
        obtain ⟨zp,zl,d⟩ := hz
        refine ⟨b,?_,?_⟩
        · by_contra! q
          have := (bridge (sub (show z ∈ strip h w from ⟨zp,zl,d⟩)) zl q).1
          rw [show a z = p-x by omega] at bk
          rw [link] at back
          omega
        · intro q;rw [q] at bk;omega
      by_cases same : u=w
      · subst u;omega
      have := m.1
      exact ih h lt w (by omega) (restrict A sub closed) u ⟨mem.1,by omega,same⟩ big
    · have sub : strip h x ⊆ strip n x := by
        rintro z ⟨b,c,d⟩
        exact ⟨b,by omega,d⟩
      have closed (z) (hz : z ∈ strip h x) (pos : 0 < a z) : a z ∈ strip h x := by
        obtain ⟨b,_,d⟩ := (A.pair (sub hz) pos).1
        exact ⟨b,le_of_not_gt fun q => jump ⟨z,sub hz,hz.2.1,q⟩,d⟩
      exact ih h lt x (by omega) (restrict A sub closed) u ⟨mem.1,by omega,mem.2.2⟩ big
end PrimeWalk
#print axioms PrimeWalk.oneHole
