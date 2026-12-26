import Quartic
namespace Sun

theorem left_ray (n : ℤ) (hn : 0 ≤ n) : Rep (-18300 - 25200*n) := by
  refine ⟨262 + 648*n + 1104*n^2 + 1206*n^3 + 720*n^4 + 216*n^5 + 27*n^6,
    32 + 68*n + 96*n^2 + 48*n^3 + 9*n^4, 26 + 52*n + 24*n^2 + 6*n^3,
    by positivity, by positivity, by positivity, ?_⟩
  ring

#print axioms left_ray
end Sun
