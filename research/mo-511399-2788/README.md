# MathOverflow 511399

The [question](https://mathoverflow.net/questions/511399) asks for six distinct positive inputs for a single triple. This is partial work. No six-input example was found.

* Certificate.lean reduces the target to the sorted coefficients, two vectors of length six, positivity, injectivity and the pointwise square equations.
* Chord.lean rules out a line with rational slope through (0,1) meeting two distinct positive integer inputs. Negating the ordinate covers (0,−1). Both files compiled independently using Lean 4.33.1. The .out files give the axiom lists.
* Run `python3 secants.py examples.txt` and `python3 four.py examples.txt` in a scratch directory for the small input sample. Each row has a b c followed by distinct positive inputs. The scripts add three control cases. The full local dataset had 95,739 rows before adding those controls.
* With A = abc, the change X = Ax, Y = Ay makes the cubic monic. The second script adds signed pairs using integer homogeneous coordinates, retaining only positive integral inputs. It also uses the three rational points with Y = 0. It skips pairs with equal X in the second round. This search is incomplete.
* The full first search found no additions. On 42,645 cases with at least three hits, the second found 21 extensions from four to five. All 21 satisfy Sadowski's parameterization a = 1, b = 12t + 7, c = 12t² + 19t + 8. The sample includes those starting rows and the five-hit controls.
* After four.py writes lift, run `python3 span.py` in the same directory with examples.txt. This forms combinations of the point over zero and the five known positive inputs, with coefficients from −2 to 2 up to overall sign, plus the three rational two-torsion shifts. The 33 cases yielded 248,569 finite combinations counted with multiplicity before shifts. No sixth positive input appeared.
