# Exact comparison of the 28-block solutions

Both routes produce the **same 96 distinct marked records**. Dropping the second mark gives **48 labelled systems**, each seen twice. Only board 4+2 contributes. Keeping the distinguished pair {24,25} fixed as a set gives two isomorphism classes of sizes 16 and 32. Allowing all point permutations gives **one isomorphism class** among the 48.

These counts concern systems with at least two uncovered pairs of full points. They do not classify all 28-block systems.

## Run

From this directory use Python 3.10+ and a C11 compiler with GCC-compatible builtins. The default compiler is `cc`. Set `CC` to an alternative compiler executable if needed.

```sh
python3 -B compare.py
python3 -B orbits.py
```

To regenerate the two included exports and compare their exact bytes as well, run

```sh
python3 -B compare.py --export
cmp direct.jsonl expanded.jsonl
python3 -B orbits.py
```

The first command in the second block replaces the two generated exports. All source files and the original certificate remain unchanged. The C executable and instrumented source exist only in a temporary directory. The scripts use the sibling paths `../A27_133_Gegenpruefung` and `../minimal/cert28`.

## Why this checks equality

* **Direct search.** The script moves the declaration of P and R earlier in a temporary copy of `i2.c` and adds a print statement for each verified solution. The enumeration, validation and extension tests are retained. The program runs separately for each of the four boards.
* **Certificate replay.** The supplied Python checker runs its complete verification. The wrapper observes the pair and permutation records being read and captures each witness after its original validation. For each of the 17 witnesses it applies every permutation listed for that witness's pair representative. There is a unique way to extend the permutation to points 24 and 25 that preserves the twelve base blocks. A transposition of the two axes exchanges these points. Both the marked pair and every point of each of the 28 blocks are transformed.
* **Exact comparison.** Each JSON line contains the board name, sorted second pair and lexicographically sorted list of 28 sorted blocks. Cell labels 0 through 23 are retained. The script rechecks the pairs and degrees of each record, rejects duplicate records and compares the sets of full tuples in both directions. No hash or count serves as the equality criterion. A negative control changes one mark while preserving every block and both list lengths.
* **Removing marks.** Every system has exactly three uncovered full pairs. One is {24,25}. The two remaining choices of second mark both occur exactly once for each of the 48 distinct systems.

## Why the isomorphism test is exhaustive

Any isomorphism to a labelled system in this list sends some uncovered full pair to {24,25}. In the fixed-pair test it must send {24,25} itself there. The optional orbit program tries both orientations of each allowed pair. Its two pencils of six blocks determine the rows and columns. For every row permutation, the program matches each column to every target column having precisely the corresponding occupied rows. The target axes are common to all systems on board 4+2.

Every cell is the unique intersection of a row and a column. This determines all images of the other 24 points. Only bijections are retained. Applying each one to all 28 blocks produces the exact orbit, whose containment in the common export is checked. In particular the single unrestricted orbit was verified by actual relabellings of a single system.
